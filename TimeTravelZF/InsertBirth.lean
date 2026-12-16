import TimeTravelZF.CollectionCall

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game GraphFacts

variable {N x y j : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {e d : Evidence}

theorem ceiling (sat : s.now.Saturated) (hx : x < s.now.dots.length)
    (roof : Valid N check L s (.roof (pt s y)) e)
    (edge : Valid N check L s (.prec (pt s x) (pt s y)) d) :
    ∃ j, RoofAt s j ∧ pt s j = pt s y ∧ s.now.below x j = true := by
  have inv {a : Ref} (h : Valid N check L s (.roof a) e) : ∃ i, RoofAt s i ∧ pt s i = a := by
    cases h with
    | roof r => exact ⟨_,r,rfl⟩
  obtain ⟨j,r,eq⟩ := inv roof
  obtain ⟨i,k,ei,ek,hi,hk,path⟩ := edge.pathData
  have a := pt_same sat hx hi ei
  have b := pt_same sat hk r.bound (ek.symm.trans eq.symm)
  refine ⟨j,r,eq,?_⟩
  obtain ⟨_,_,g⟩ := sat
  simp only [Board.same,Board.below,g,List.contains_iff_mem] at a b path ⊢
  exact same_down_same a path b

theorem between (hx : x < s.now.dots.length) (hy : y < s.now.dots.length)
    (sat : s.now.Saturated) (roof : RoofAt s j) (eq : pt s j = pt s y)
    (edge : s.now.below x j = true) (drawn : draw N s x 2 = some u)
    (out : u.now.Saturated) :
    let v := s.now.dots.length+1
    u.now.below x v = true ∧ u.now.below v y = true := by
  let b := paidBoard N s x
  let c := b.birth N (some x)
  let d := c.birth N (some b.now.dots.length)
  have size : c.now.dots.length = s.now.dots.length+1 := by simp [c,b,paidBoard,State.birth]
  have base : b.now.dots.length < c.now.dots.length := by rw [size]; exact Nat.lt_succ_self _
  have first := birth_pass N b (some x) 0
  have second := birth_pass N c (some b.now.dots.length) 0
  have endPass : Passage d u id 0 := by rw [draw_result drawn]; exact roof_pass N 2 d 0
  have pass : Passage c u id 0 := second.comp endPass
  have live := Passage.of_draw drawn 0
  have below := pass.below (first.toGraded.valid hx) base (over_base N hx)
  have len : c.now.dots.length < d.now.dots.length := by simp [d,State.birth]
  have lower := endPass.below (second.toGraded.valid base) len (over_base N base)
  have top := roof.carry (paid_pass N s x 0)
  have upper := endPass.below len (second.toGraded.valid (first.toGraded.valid top.bound))
    (under_ceiling N (top.carry first) (under_ceiling N top edge))
  have same := live.same roof.bound hy (pt_same sat roof.bound hy eq)
  have valid := endPass.toGraded.valid len
  obtain ⟨_,_,g⟩ := out
  dsimp only
  rw [← size]
  simp only [Board.same,Board.below,g,List.contains_iff_mem,id_eq] at below lower upper same valid ⊢
  exact ⟨down_trans below lower,same_down_same (same_refl valid) upper same⟩

def labels (s : State) (L : Ledger) (C : ZF.Formula) (params : List Nat) :=
  stamp L (s.archive.length+1) (.insert C params)

theorem two (drawn : draw N s x 2 = some u) (ticks : L.length ≤ s.archive.length)
    (bound : ∀ i ∈ params, i < s.now.dots.length)
    (paid : sourceGrade (F.embed C) + 3 ≤ N) (scopeOK : C.Scoped (params.length+1))
    (room : 1 < u.now.budget) :
    let M := labels s L C params
    M.length ≤ u.archive.length ∧
    Support N (s.now.dots.length+1) (s.archive.length+1) u M C params .left ∧
    Support N (s.now.dots.length+1) (s.archive.length+1) u M C params .right := by
  rw [draw_result drawn] at room ⊢
  let b := paidBoard N s x
  let c := b.birth N (some x)
  let d := c.birth N (some b.now.dots.length)
  have size : c.now.dots.length = s.now.dots.length+1 := by simp [c,b,paidBoard,State.birth]
  have tick : c.archive.length = s.archive.length+1 := by simp [c,b,paidBoard,State.birth]
  have len : d.now.dots.length = s.now.dots.length+1+1 := by simp [d,State.birth,size]
  have ticks' : d.archive.length = s.archive.length+1+1 := by simp [d,State.birth,tick]
  have last := born c N (some b.now.dots.length)
  rw [size,tick] at last
  have le := Nat.le_succ_of_le ticks
  have tag := stamp_at le (.insert C params)
  have early := fun i hi => Nat.lt_succ_of_lt (bound i hi)
  refine ⟨?_,fromTail len ticks' paid early last room ?_,fromTail len ticks' paid early last room ?_⟩
  · apply Nat.le_trans _ (archive_le (roof_pass N 2 d 0))
    rw [labels,stamp_length le,ticks']
    exact Nat.le_refl _
  all_goals simp only [specialTest,decide_eq_true_eq]; exact ⟨tag,scopeOK⟩

end TimeTravelZF.Aux.Replay.Trigger
