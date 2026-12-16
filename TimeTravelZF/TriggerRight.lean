import TimeTravelZF.LeftCall

/-! Bring a late argument below the full copy of the insert. A value of
C uses the shifted argument and the original parameter representatives. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game GraphFacts

variable {N x v k : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {e yes no : Evidence}

theorem pathAt (sat : s.now.Saturated) (hx : x < s.now.dots.length)
    (hv : v < s.now.dots.length)
    (h : Valid N check L s (.prec (pt s x) (pt s v)) e) : s.now.below x v = true := by
  obtain ⟨i,j,eq,eq',hi,hj,edge⟩ := h.pathData
  have a := pt_same sat hx hi eq
  have b := pt_same sat hj hv eq'.symm
  obtain ⟨_,_,g⟩ := sat
  simp only [Board.same,Board.below,g,List.contains_iff_mem] at a b edge ⊢
  exact same_down_same a edge b

structure ReadySeal (N : Nat) (check : EntryTest) (L : Ledger) (s : State)
    (x v k : Nat) (params : List Nat) (C : ZF.Formula) (yes no : Evidence) : Prop where
  pivot : s.now.dots[v]? = some (dot N v k false)
  label : L[k]? = some (some (.insert C params))
  member : x < s.now.dots.length
  edge : s.now.below x v = true
  width : (F.embed C).obj ≤ params.length+1
  early : ∀ i, i+1 < (F.embed C).obj → coords params i < v
  arg : Valid N check L s (instanceAt s x params C) yes
  denied : Valid N check L s (.neg (.mem (pt s x) (pt s v))) no

theorem prepareRight (h : Support N v k s L C params .right)
    (ret : Returned N v k s u L C params .right) (sa : s.now.Saturated) (sb : u.now.Saturated)
    (hx : x < s.now.dots.length) (edge : Valid N check L s (.prec (pt s x) (pt s v)) e)
    (arg : Valid N check L s (instanceAt s x params C) yes)
    (denied : Valid N check L s (.neg (.mem (pt s x) (pt s v))) no) :
    ReadySeal N check L u (v+2+x) v k params C (yes.send ((v+2) + ·)) (no.send ((v+2) + ·)) := by
  have test := ret.special
  simp only [specialTest,decide_eq_true_eq] at test
  have width := (F.embed_fits test.2 0).1
  have early : ∀ i, i+1 < (F.embed C).obj → coords params i < v :=
    fun i hi => h.coord (by omega)
  have valid : ∀ i, i < (F.embed C).obj → ZF.push x (coords params) i < s.now.dots.length := by
    intro i hi
    cases i with
    | zero => exact hx
    | succ i => exact Nat.lt_trans (early i hi) h.valid
  have paid := h.paid
  have m := ret.pass
  have live := m.toGraded.valid hx
  have eq := ret.align v (Nat.le_refl _)
  refine ⟨ret.last,test.1,live,?_,width,early,?_,?_⟩
  · have path := m.below hx h.valid (pathAt sa hx h.valid edge)
    obtain ⟨_,_,g⟩ := sb
    simp only [Board.same,Board.below,g,List.contains_iff_mem] at eq path ⊢
    exact same_down_same (same_refl live) path (same_symm eq)
  · unfold instanceAt at arg ⊢
    have shifted := arg.transport m sa sb (Extends.refl _) (by
      unfold onBoard actual
      rw [grade_close]
      omega)
    rw [send_onBoard m.toGraded sa sb _ _ _ valid] at shifted
    rw [onBoard_congr sb (F.embed C) _ (((v+2) + ·) ∘ ZF.push x (coords params)) [] ?_]
    · exact shifted
    · intro i hi
      cases i with
      | zero => exact sb.refl live
      | succ i => exact ret.align _ (Nat.le_of_lt (early i hi))
  · have shifted := denied.transport m sa sb (Extends.refl _) (by simp only [Body.grade]; omega)
    rw [Body.send,Body.send,send_pt m sa sb hx,send_pt m sa sb h.valid] at shifted
    rw [show pt u v = pt u (v+2+v) from congrArg Ref.point (point_eq sb eq)]
    exact shifted

end TimeTravelZF.Aux.Replay.Trigger
