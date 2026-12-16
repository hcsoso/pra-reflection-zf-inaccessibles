import TimeTravelZF.GraphFacts

/-! Section 2 of Returning below the key. Slot zero is the unique
permanent boundary. The other slots are one-based. A tick identifies a
birth page in the archive, distinct from its width after previous trips. -/
set_option autoImplicit false
namespace TimeTravelZF.Mahlo
open Dots

inductive Kind where
  | insert
  | plain
  | boundary (level : Nat)
  deriving DecidableEq, Repr

inductive Birth where
  | insert (x : Nat)
  | plain (ceiling : Option Nat)
  | boundary (parent : Nat)
  deriving DecidableEq, Repr

structure Dot where
  kind : Kind
  tick : Nat
  credit : Nat
  hist : List Nat
  deriving Repr

structure Mark where
  x : Nat
  z : Nat
  coord : Option Nat
  deriving DecidableEq, Repr

structure Board where
  dots : List Dot
  graph : Graph
  marks : List Mark
  counter : Nat
  pointer : Option Nat
  deriving Repr

structure State where
  pages : List Board
  now : Board
  deriving Repr

inductive Move where
  | draw (batch : List Birth)
  | descend (x : Nat)
  | travel (mark : Mark) (t pivot : Nat)
  deriving Repr

def seed (n N : Nat) : State :=
  ⟨[],⟨[⟨.boundary n,0,0,[]⟩],⟨[(0,0)],[]⟩,[],N,none⟩⟩

def Board.below (b : Board) (x y : Nat) := b.graph.down.contains (x,y)
def Board.same (b : Board) (x y : Nat) := b.graph.same.contains (x,y)
def Board.roof (b : Board) (x : Nat) : Bool := b.dots[x]?.any (·.kind != .insert)
def Board.level (b : Board) (x : Nat) : Option Nat := do
  let d ← b.dots[x]?
  match d.kind with
  | .boundary i => some i
  | _ => none

def Board.region (b : Board) (cap : Option Nat) :=
  (List.range b.dots.length).filter (fun i => cap.all (b.below i))

def Board.arrows (b : Board) (cap : Option Nat) : Edges :=
  (b.region cap).map (·,b.dots.length) ++ cap.toList.map (b.dots.length,·)

def Board.plan (b : Board) : Birth → Option (Kind × Edges)
  | .insert x => do
    guard (x < b.dots.length)
    let above := (List.range b.dots.length).filter fun i => b.roof i && b.below x i
    return (.insert,(x,b.dots.length) :: above.map (b.dots.length,·))
  | .plain cap => do
    guard (cap.all fun i => (b.level i).isSome)
    return (.plain,b.arrows cap)
  | .boundary a => do
    let i ← b.level a
    guard (0 < i)
    return (.boundary (i-1),b.arrows (some a))

/-- The previous birth is reset at the start of every draw. -/
def newMarks (i : Nat) (prev : Option Birth) : Birth → List Mark
  | .boundary a => [⟨i,i,some a⟩]
  | .plain none =>
    match prev with
    | some (.insert _) | some (.plain _) => [⟨i-1,i,none⟩]
    | _ => []
  | .plain (some a) =>
    if prev = some (.plain (some a)) then [⟨i-1,i,some a⟩] else []
  | .insert _ => []

def birth (N : Nat) (s : State) (prev : Option Birth) (a : Birth) : Option State := do
  let b := s.now
  let i := b.dots.length
  let (kind,edges) ← b.plan a
  let d : Dot := ⟨kind,s.pages.length,N,List.range i⟩
  return ⟨s.pages ++ [b],{ b with
    dots := b.dots ++ [d]
    graph := Graph.saturate (i+1) b.graph.same (b.graph.down ++ edges)
    marks := b.marks ++ newMarks i prev a }⟩

def births (N : Nat) (s : State) (prev : Option Birth) : List Birth → Option State
  | [] => some s
  | a :: rest => (birth N s prev a).bind fun u => births N u (some a) rest

def draw (N : Nat) (s : State) (batch : List Birth) : Option State := do
  guard (0 < s.now.counter ∧ batch.length > 0)
  births N {s with now := {s.now with counter := s.now.counter-1}} none batch

def descend (N : Nat) (s : State) (x : Nat) : Option State := do
  guard (x < s.now.dots.length ∧ s.now.pointer.all (s.now.below x) = true)
  return {s with now := {s.now with counter := N, pointer := some x}}

/-- Shift only ordinary dots. The coordinate of a mark stays on its birth page. -/
def right (width : Nat) (i : Nat) := if i = 0 then 0 else width - 1 + i

def Dot.carry (width cap : Nat) (d : Dot) : Dot :=
  {d with credit := min d.credit cap, hist := d.hist.map (right width)}

def Mark.carry (width : Nat) (m : Mark) : Mark :=
  {m with x := right width m.x, z := right width m.z}

def edgesAt (width : Nat) (es : Edges) : Edges :=
  es.map fun (i,j) => (right width i,right width j)

def glue (p b : Board) (key marker pivot : Dot) (j : Nat) : Edges :=
  let w := p.dots.length
  let params := pivot.hist.zip (key.hist.map (right w))
  let lower := ((List.range w).zip marker.hist).filter fun (i,_) => p.below i j
  p.graph.same ++ edgesAt w b.graph.same ++ params ++
    lower.map fun (i,v) => (i,right w v)

def links (p b : Board) (cap : Option Nat) (z : Nat) : Edges :=
  p.graph.down ++ edgesAt p.dots.length b.graph.down ++
    (p.region cap).map (·,right p.dots.length z)

def paste (p b : Board) (key marker pivot : Dot) (j z : Nat) (cap : Option Nat) : Board :=
  let w := p.dots.length
  let dots := p.dots ++ b.dots.tail.map (Dot.carry w (key.credit-1))
  {p with
    dots := dots
    marks := p.marks ++ b.marks.map (Mark.carry w)
    graph := Graph.saturate dots.length (glue p b key marker pivot j) (links p b cap z)}

def travel (N : Nat) (s : State) (m : Mark) (t j : Nat) : Option State := do
  let b := s.now
  guard (m ∈ b.marks ∧ 0 < t ∧ 0 < j)
  let key ← b.dots[m.x]?
  let marker ← b.dots[t]?
  guard (marker.kind != .insert)
  let p ← s.pages[marker.tick]?
  let pivot ← p.dots[j]?
  let image ← marker.hist[j]?
  guard (0 < key.credit ∧ pivot.credit = N ∧ b.same image m.x = true ∧ pivot.tick = key.tick)
  let cap ← match m.coord with
    | none => some none
    | some e => pivot.hist[e]?.map some
  return ⟨s.pages,paste p b key marker pivot j m.z cap⟩

def step (N : Nat) (s : State) : Move → Option State
  | .draw batch => draw N s batch
  | .descend x => descend N s x
  | .travel m t j => travel N s m t j

def run (N : Nat) (s : State) : List Move → Option State
  | [] => some s
  | a :: rest => (step N s a).bind fun u => run N u rest

def legal (n N : Nat) (moves : List Move) :=
  decide (0 < N) && (run N (seed n N) moves).isSome

end TimeTravelZF.Mahlo
