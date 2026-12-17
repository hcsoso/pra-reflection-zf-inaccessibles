import TimeTravelZF.ZeroBoard
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

def instruction : Option Nat → Birth
  | none => .roof 0
  | some x => .insert x

def arrows (p : Game.Board) : Option Nat → Dots.Edges
  | none => (List.range p.dots.length).map (·,p.dots.length)
  | some x => (x,p.dots.length) :: (p.ceilings x).map (p.dots.length,·)

theorem plan (p : Game.Board) (g : Dots.Edges) (o : Option Nat)
    (ok : o.all (fun x => decide (x < p.dots.length)) = true) :
    (board p g).plan 0 (instruction o) = some (0,o.isNone,arrows p o) := by
  cases o with
  | none => simp [instruction,Board.plan,region,width,arrows,guard]
  | some x =>
    simp at ok
    simp [instruction,Board.plan,width,ok,level,guard,roof,arrows,Game.Board.ceilings]
    <;> rfl

def fresh (s : Game.State) (N : Nat) (o : Option Nat) : Game.Dot :=
  ⟨o.isNone,s.archive.length,N,List.range s.now.dots.length⟩

def add (p : Game.Board) (d : Game.Dot) : Game.Board := {p with dots := p.dots ++ [d]}

def marks (p : Game.Board) (c r : Bool) : Dots.Edges :=
  if c && r && (0 : Nat) == 0 then [(p.dots.length-1,p.dots.length)] else []

theorem Match.birth (h : Match s t) (N : Nat) (o : Option Nat) (c : Bool)
    (ok : o.all (fun x => decide (x < s.now.dots.length)) = true)
    (cont : o.isNone = true → 0 < s.now.dots.length → c = true) :
    ∃ u, Inaccessible.birth 0 (N+1) t c (instruction o) = some u ∧
      Match (s.birth N o) u := by
  obtain ⟨g,hg,eq⟩ := h.live
  let d := fresh s N o
  let f := marks s.now c o.isNone
  let b := add s.now d
  let e := s.now.graph.same
  let a := s.now.graph.down ++ arrows s.now o
  refine ⟨⟨t.pages ++ [t.now],(board b (g ++ f)).close 0 e a⟩,?_,?_⟩
  · simp only [Inaccessible.birth,eq,plan _ _ _ ok,bind,Option.bind_some,
      pure,width,level,h.size]
    simp only [board,b,add,List.map_append,List.map_cons,List.map_nil,d,fresh,raiseDot,
      f,marks,a,e]
  · have cover : Covers b.dots (g ++ f) := by
      apply hg.add (d := d) rfl
      intro hr pos
      change o.isNone = true at hr
      simp [f,marks,cont hr pos,hr]
    rw [close]
    unfold Game.State.birth
    apply h.save
    refine ⟨g ++ f,cover,?_⟩
    simp only [b,add,List.length_append,List.length_singleton,a,e]
    cases o <;> rfl

theorem many (N : Nat) (t : State) (c : Bool) (xs ys : List Birth) :
    births 0 N t c (xs ++ ys) =
      (births 0 N t c xs).bind (fun u => births 0 N u (c || !xs.isEmpty) ys) := by
  induction xs generalizing t c with
  | nil => cases c <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append,births]
    cases birth 0 N t c x with
    | none => rfl
    | some u => cases c <;> exact ih u true

end TimeTravelZF.Inaccessible.Zero
