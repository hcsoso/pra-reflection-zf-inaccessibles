import TimeTravelZF.ZeroBatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

def paid (s : Game.State) (N x : Nat) : Game.State :=
  let refill := s.now.budget == 1
  { s with now := {s.now with budget := if refill then N else s.now.budget-1, pointer := if refill then some x else s.now.pointer} }

def moves (p : Game.Board) (x k : Nat) : List Move :=
  let a := Move.draw (batch k x p.dots.length)
  if p.budget == 1 then [.descend x,a] else [a]

theorem Match.controls (h : Match s t) (N x : Nat) :
    Match (paid s N x) {t with now := {t.now with
      counter := (paid s N x).now.budget, pointer := (paid s N x).now.pointer}} := by
  obtain ⟨g,c,eq⟩ := h.live
  exact ⟨⟨g,c,by rw [eq]; rfl⟩,h.size,h.saved⟩

theorem Match.draw (h : Match s t) {k : Nat} {v : Game.State}
    (ok : Game.draw N s x k = some v) :
    ∃ u, run 0 (N+1) t (moves s.now x k) = some u ∧ Match v u := by
  simp only [Game.draw,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,first,_,second,rfl⟩ := ok
  obtain ⟨pos,lt,_,money⟩ := checked first
  have pin := checked second
  obtain ⟨g,_,eq⟩ := h.live
  obtain ⟨u,hu,rel⟩ := (h.controls N x).batchOK N k x pos lt
  refine ⟨u,?_,rel⟩
  have ne : batch k x s.now.dots.length ≠ [] := by
    cases k with
    | zero => omega
    | succ => simp [batch,inserts]
  have wid : t.now.width 0 = s.now.dots.length := by rw [eq,width]
  have cnt : t.now.counter = s.now.budget := by rw [eq]; rfl
  have ptr : t.now.pointer = s.now.pointer := by rw [eq]; rfl
  have down : t.now.below x = s.now.below x := by rw [eq]; rfl
  change births 0 (N+1) _ false (batch k x s.now.dots.length) = some u at hu
  by_cases e : s.now.budget = 1
  · simp [e] at pin
    simp only [paid,beq_iff_eq.mpr e,ite_true] at hu
    simp [moves,e,run,step,descend,guard,wid,lt,ptr,down,pin,Inaccessible.draw,ne,hu]
  · simp only [paid,beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,ite_false] at hu
    simp [moves,e,run,step,Inaccessible.draw,guard,cnt,money,ne,ptr,hu]

end TimeTravelZF.Inaccessible.Zero
