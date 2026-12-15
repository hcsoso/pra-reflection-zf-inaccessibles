import Dots.Graph

/-!
# The game in Section 3

The slot of an individual is its position in the current list. On a trip the restored
individuals come first, followed by the current individuals, so both injections are
explicit. The archive is indexed by birth tick. A history stores the image of its
birth page in slot order. In particular equality of points does not change a history.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game

open Dots (Graph Edges)

structure Dot where
  roof : Bool
  tick : Nat
  credit : Nat
  hist : List Nat
  deriving Repr, DecidableEq

structure Board where
  dots : List Dot
  graph : Graph
  budget : Nat
  pointer : Option Nat
  deriving Repr

structure State where
  archive : List Board
  now : Board
  deriving Repr

/-- The pivot names a witness in the saved page for the existential test in a trip. -/
inductive Move where
  | draw (base count : Nat)
  | trip (x z y t pivot : Nat)
  deriving Repr, DecidableEq

def Board.below (b : Board) (i j : Nat) : Bool := b.graph.down.contains (i, j)

def Board.same (b : Board) (i j : Nat) : Bool := b.graph.same.contains (i, j)

def Board.isRoof (b : Board) (i : Nat) : Bool := b.dots[i]?.any Dot.roof

def Board.ceilings (b : Board) (x : Nat) : List Nat :=
  (List.range b.dots.length).filter fun i ↦ b.isRoof i && b.below x i

/-- Save the page before each birth, even in the middle of one draw. -/
def State.birth (s : State) (N : Nat) (base : Option Nat) : State :=
  let b := s.now
  let i := b.dots.length
  let dot : Dot := ⟨base.isNone, s.archive.length, N, List.range i⟩
  let edges := match base with
    | none => (List.range i).map (·, i)
    | some x => (x, i) :: (b.ceilings x).map (i, ·)
  let graph := Graph.saturate (i + 1) b.graph.same (b.graph.down ++ edges)
  ⟨s.archive ++ [b], { b with dots := b.dots ++ [dot], graph }⟩

def seed (N : Nat) : State :=
  let empty : State := ⟨[], ⟨[], ⟨[], []⟩, N, none⟩⟩
  (empty.birth N none).birth N none

def inserts (N : Nat) : Nat → Nat → State → State
  | 0, _, s => s
  | k + 1, x, s => inserts N k s.now.dots.length (s.birth N (some x))

def roofs (N : Nat) : Nat → State → State
  | 0, s => s
  | k + 1, s => roofs N k (s.birth N none)

/-- Both parts of the draw share the updated controls. Only a refill compares the pin. -/
def draw (N : Nat) (s : State) (x k : Nat) : Option State := do
  let b := s.now
  guard (0 < k ∧ x < b.dots.length ∧ b.ceilings x ≠ [] ∧ 0 < b.budget)
  let refill := b.budget == 1
  guard (!refill || b.pointer.all (fun p ↦ b.below x p))
  let first := { b with budget := if refill then N else b.budget - 1,
                         pointer := if refill then some x else b.pointer }
  return roofs N k (inserts N k x { s with now := first })

/-- Literal equality of the two sets of individuals in the companion condition. -/
def companion (x : Nat) (key next : Dot) : Bool :=
  next.roof && next.hist.contains x &&
    key.hist.all (fun v ↦ next.hist.contains v) &&
    next.hist.all (fun v ↦ v == x || key.hist.contains v)

theorem companion_iff (x : Nat) (key next : Dot) :
    companion x key next = true ↔ next.roof = true ∧
      ∀ v, v ∈ next.hist ↔ v ∈ key.hist ∨ v = x := by
  simp only [companion, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨roof, last⟩, old⟩, only⟩
    refine ⟨roof, fun v ↦ ⟨fun hv ↦ (only v hv).symm, ?_⟩⟩
    rintro (hv | rfl)
    · exact old v hv
    · exact last
  · rintro ⟨roof, h⟩
    exact ⟨⟨⟨roof, (h x).2 (.inr rfl)⟩, fun v hv ↦ (h v).2 (.inl hv)⟩,
      fun v hv ↦ ((h v).1 hv).symm⟩

def Dot.carry (shift cap : Nat) (d : Dot) : Dot :=
  { d with credit := min d.credit cap, hist := d.hist.map (shift + ·) }

def shiftEdges (m : Nat) (es : Edges) : Edges := es.map fun (i, j) ↦ (m + i, m + j)

/-- Glue corresponding history entries, then the strict lower set of the pivot.
The bridge uses the companion of X. Controls come from the saved page. -/
def paste (past current : Board) (key mark pivot : Dot) (j z : Nat) : Board :=
  let m := past.dots.length
  let future := current.dots.map (Dot.carry m (key.credit - 1))
  let history := pivot.hist.zip (key.hist.map (m + ·))
  let lower := ((List.range m).zip mark.hist).filter (fun (i, _) ↦ past.below i j)
  let glue := past.graph.same ++ shiftEdges m current.graph.same ++ history ++
    lower.map (fun (i, v) ↦ (i, m + v))
  let edges := past.graph.down ++ shiftEdges m current.graph.down ++
    (List.range m).map (·, m + z)
  { past with dots := past.dots ++ future,
              graph := Graph.saturate (m + current.dots.length) glue edges }

def tripBoard (N : Nat) (s : State) (x z y t j : Nat) : Option Board := do
  let b := s.now
  let key ← b.dots[x]?
  let upper ← b.dots[z]?
  let first ← b.dots[y]?
  let mark ← b.dots[t]?
  guard (companion x key upper && first.roof && companion y first mark)
  let past ← s.archive[mark.tick]?
  let pivot ← past.dots[j]?
  let image ← mark.hist[j]?
  guard (0 < key.credit ∧ pivot.credit = N ∧ b.same image x = true)
  return paste past b key mark pivot j z

def trip (N : Nat) (s : State) (x z y t j : Nat) : Option State :=
  (tripBoard N s x z y t j).map fun b ↦ ⟨s.archive, b⟩

def step (N : Nat) (s : State) : Move → Option State
  | .draw x k => draw N s x k
  | .trip x z y t j => trip N s x z y t j

def run (N : Nat) (s : State) : List Move → Option State
  | [] => some s
  | a :: h => (step N s a).bind fun next ↦ run N next h

theorem run_append (N : Nat) (s : State) (h b : List Move) :
    run N s (h ++ b) = (run N s h).bind (fun t ↦ run N t b) := by
  induction h generalizing s with
  | nil => rfl
  | cons a h ih =>
    simp only [List.cons_append, run]
    cases step N s a with
    | none => rfl
    | some t => exact ih t

def Legal (N : Nat) (h : List Move) : Prop := 0 < N ∧ ∃ s, run N (seed N) h = some s

theorem closed (N : Nat) (h b : List Move) (ok : Legal N (h ++ b)) : Legal N h := by
  obtain ⟨positive, t, ht⟩ := ok
  rw [run_append, Option.bind_eq_some_iff] at ht
  obtain ⟨s, hs, _⟩ := ht
  exact ⟨positive, s, hs⟩

theorem initial {N : Nat} (positive : 0 < N) : Legal N [] := ⟨positive, seed N, rfl⟩

/-- In a successful trip the archive is unchanged. -/
theorem trip_archive {N x z y t j : Nat} {s u : State}
    (ok : trip N s x z y t j = some u) : u.archive = s.archive := by
  unfold trip at ok
  cases h : tripBoard N s x z y t j <;> rw [h] at ok
  case none => contradiction
  case some b => cases ok; rfl

end TimeTravelZF.Game
