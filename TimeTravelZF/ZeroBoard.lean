import TimeTravelZF.ZeroCompanion
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

def raiseDot (d : Game.Dot) : Dot := ⟨0,d.roof,d.tick,d.credit+1,d.hist⟩

def board (p : Game.Board) (g : Dots.Edges) : Board :=
  ⟨p.dots.map raiseDot,p.graph,g,p.budget,p.pointer⟩

structure Match (s : Game.State) (t : State) : Prop where
  live : ∃ g, Covers s.now.dots g ∧ t.now = board s.now g
  size : t.pages.length = s.archive.length
  saved : ∀ ⦃i : Nat⦄ ⦃p : Game.Board⦄, s.archive[i]? = some p → ∃ g, Covers p.dots g ∧
    t.pages[i]? = some (board p g)

theorem Match.save (h : Match s t) {p : Game.Board} {u : Board}
    (live : ∃ g, Covers p.dots g ∧ u = board p g) :
    Match ⟨s.archive ++ [s.now],p⟩ ⟨t.pages ++ [t.now],u⟩ := by
  refine ⟨live,by simp [h.size],?_⟩
  intro i q hq
  change (s.archive ++ [s.now])[i]? = some q at hq
  change ∃ g, Covers q.dots g ∧ (t.pages ++ [t.now])[i]? = some (board q g)
  by_cases lt : i < s.archive.length
  · rw [List.getElem?_append_left lt] at hq
    rw [List.getElem?_append_left (by rw [h.size]; exact lt : i < t.pages.length)]
    exact h.saved hq
  have len := (List.getElem?_eq_some_iff.mp hq).choose
  simp only [List.length_append,List.length_singleton] at len
  have ei : i = s.archive.length := by omega
  subst i
  simp at hq
  subst q
  rw [← h.size]
  simpa using h.live

theorem level (p : Game.Board) (g : Dots.Edges) (i : Nat) : (board p g).level 0 i = 0 := by
  simp [Board.level,board,List.getElem?_map]
  cases p.dots[i]? <;> rfl

theorem width (p : Game.Board) (g : Dots.Edges) : (board p g).width 0 = p.dots.length := by
  simp [Board.width,board]

theorem noAuto (p : Game.Board) (g : Dots.Edges) : (board p g).automatic 0 = [] := by
  simp [Board.automatic,Dots.Graph.select,level]

theorem region (p : Game.Board) (g : Dots.Edges) :
    (board p g).region 0 0 = List.range p.dots.length := by
  simp [Board.region,level,width]

theorem roof (p : Game.Board) (g : Dots.Edges) (i : Nat) :
    (board p g).roof 0 i = p.isRoof i := by
  simp [Board.roof,Board.ordinary,board,Game.Board.isRoof,List.getElem?_map]
  cases p.dots[i]? <;> rfl

theorem lookup (g : Dots.Edges) (e : p.dots[i]? = some d) :
    (board p g).ordinary 0 i = some (raiseDot d) := by
  simp [Board.ordinary,board,List.getElem?_map,e]

theorem close (p : Game.Board) (g e a : Dots.Edges) :
    (board p g).close 0 e a =
      board {p with graph := Dots.Graph.saturate p.dots.length e a} g := by
  unfold Board.close
  rw [noAuto,width,List.append_nil]
  rfl

theorem checked {P : Prop} [Decidable P] {v : Unit}
    (h : (guard P : Option Unit) = some v) : P := by
  by_cases hp : P
  · exact hp
  · simp [guard,hp] at h

end TimeTravelZF.Inaccessible.Zero
