import TimeTravelZF.GraphFacts

/-! Section 2 of Draw and time-travel with inaccessible cardinals.
The first n slots are permanent, in increasing order. Ordinary slots
follow in list order. A page number is a birth tick in the archive,
while its ordinary list length is the birth number in the paper. -/
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Dots

structure Dot where
  level : Nat
  roof : Bool
  tick : Nat
  credit : Nat
  hist : List Nat
  deriving Repr, DecidableEq

structure Board where
  dots : List Dot
  graph : Graph
  marks : Edges
  counter : Nat
  pointer : Option Nat
  deriving Repr

structure State where
  pages : List Board
  now : Board
  deriving Repr

inductive Birth where
  | roof (level : Nat)
  | insert (base : Nat)
  deriving Repr, DecidableEq

inductive Move where
  | draw (batch : List Birth)
  | descend (x : Nat)
  | travel (x z marker pivot : Nat)
  deriving Repr, DecidableEq

def Board.width (b : Board) (n : Nat) := n + b.dots.length
def Board.ordinary (b : Board) (n i : Nat) : Option Dot :=
  if i < n then none else b.dots[i-n]?
def Board.level (b : Board) (n i : Nat) :=
  if i < n then i+1 else (b.dots[i-n]?.map Dot.level).getD 0
def Board.roof (b : Board) (n i : Nat) :=
  decide (i < n) || (b.ordinary n i).any Dot.roof
def Board.below (b : Board) (i j : Nat) := b.graph.down.contains (i,j)
def Board.same (b : Board) (i j : Nat) := b.graph.same.contains (i,j)

def Board.automatic (b : Board) (n : Nat) : Edges :=
  Graph.select (b.width n) fun i j =>
    decide (b.level n i < b.level n j ∨
      (i < n ∧ n ≤ j ∧ b.level n i = b.level n j))

def Board.close (b : Board) (n : Nat) (glue arrows : Edges) : Board :=
  { b with graph := Graph.saturate (b.width n) glue (arrows ++ b.automatic n) }

def seed (n N : Nat) : State :=
  let b : Board := ⟨[],⟨[],[]⟩,[],N,none⟩
  ⟨[],b.close n [] []⟩

def Board.region (b : Board) (n level : Nat) :=
  (List.range (b.width n)).filter fun i => decide (b.level n i ≤ level)

def Board.plan (b : Board) (n : Nat) : Birth → Option (Nat × Bool × Edges)
  | .roof i => do
    guard (i ≤ n)
    return (i,true,(b.region n i).map (·,b.width n))
  | .insert x => do
    guard (x < b.width n)
    let tops := (List.range (b.width n)).filter fun i => b.roof n i && b.below x i
    return (b.level n x,false,(x,b.width n) :: tops.map (b.width n,·))

/-- The previous birth is eligible only inside the current batch. -/
def birth (n N : Nat) (s : State) (continued : Bool) (a : Birth) : Option State := do
  let b := s.now
  let j := b.width n
  let (i,roof,edges) ← b.plan n a
  let d : Dot := ⟨i,roof,s.pages.length,N,List.range j⟩
  let marks := if continued && roof && b.level n (j-1) == i then [(j-1,j)] else []
  let u := {b with dots := b.dots ++ [d], marks := b.marks ++ marks}
  return ⟨s.pages ++ [b],u.close n b.graph.same (b.graph.down ++ edges)⟩

def births (n N : Nat) (s : State) (continued : Bool) : List Birth → Option State
  | [] => some s
  | a :: rest => (birth n N s continued a).bind fun u => births n N u true rest

def draw (n N : Nat) (s : State) (batch : List Birth) : Option State := do
  guard (0 < s.now.counter ∧ batch ≠ [])
  births n N {s with now := {s.now with counter := s.now.counter-1}} false batch

def descend (n N : Nat) (s : State) (x : Nat) : Option State := do
  guard (x < s.now.width n ∧ s.now.pointer.all (s.now.below x) = true)
  return {s with now := {s.now with counter := N,pointer := some x}}

def right (n count i : Nat) := if i < n then i else count+i

def Dot.carry (n count cap : Nat) (d : Dot) : Dot :=
  {d with credit := min d.credit cap, hist := d.hist.map (right n count)}

def edgesAt (n count : Nat) (es : Edges) : Edges :=
  es.map fun (i,j) => (right n count i,right n count j)

def glue (n : Nat) (p b : Board) (key marker pivot : Dot) (j : Nat) : Edges :=
  let r := right n p.dots.length
  let params := pivot.hist.zip (key.hist.map r)
  let lower := ((List.range (p.width n)).zip marker.hist).filter fun (i,_) => p.below i j
  p.graph.same ++ edgesAt n p.dots.length b.graph.same ++ params ++
    lower.map fun (i,v) => (i,r v)

def bridges (n : Nat) (p b : Board) (z : Nat) : Edges :=
  (p.region n (b.level n z)).map (·,right n p.dots.length z)

def paste (n : Nat) (p b : Board) (key marker pivot : Dot) (j z : Nat) : Board :=
  let count := p.dots.length
  let u := {p with
    dots := p.dots ++ b.dots.map (Dot.carry n count (key.credit-1))
    marks := p.marks ++ edgesAt n count b.marks}
  u.close n (glue n p b key marker pivot j)
    (p.graph.down ++ edgesAt n count b.graph.down ++ bridges n p b z)

def travel (n N : Nat) (s : State) (x z t j : Nat) : Option State := do
  let b := s.now
  guard ((x,z) ∈ b.marks)
  let key ← b.ordinary n x
  let marker ← b.ordinary n t
  guard marker.roof
  let p ← s.pages[marker.tick]?
  let pivot ← p.ordinary n j
  let image ← marker.hist[j]?
  guard (0 < key.credit ∧ pivot.credit = N ∧ b.same image x = true ∧ pivot.tick = key.tick)
  return ⟨s.pages,paste n p b key marker pivot j z⟩

def step (n N : Nat) (s : State) : Move → Option State
  | .draw batch => draw n N s batch
  | .descend x => descend n N s x
  | .travel x z t j => travel n N s x z t j

def run (n N : Nat) (s : State) : List Move → Option State
  | [] => some s
  | a :: h => (step n N s a).bind fun t => run n N t h

def legal (n N : Nat) (h : List Move) := decide (0 < N) && (run n N (seed n N) h).isSome

theorem run_append (n N : Nat) (s : State) (h l : List Move) :
    run n N s (h ++ l) = (run n N s h).bind (fun t => run n N t l) := by
  induction h generalizing s with
  | nil => rfl
  | cons a h ih =>
    simp only [List.cons_append,run]
    cases step n N s a with
    | none => rfl
    | some t => exact ih t

theorem closed {n N : Nat} {h l : List Move} (ok : legal n N (h ++ l) = true) :
    legal n N h = true := by
  simp only [legal,Bool.and_eq_true,run_append] at ok ⊢
  refine ⟨ok.1,?_⟩
  cases e : run n N (seed n N) h with
  | none => simp [e] at ok
  | some _ => rfl

end TimeTravelZF.Inaccessible
