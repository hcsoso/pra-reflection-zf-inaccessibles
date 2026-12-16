import TimeTravelZF.TriggerRight

/-! The two-roof draw stores the positive argument on the page before
the second roof. The denial remains on the live board. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N x v k base : Nat} {s u : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {yes no : Evidence} {moves : List Move}

def sealAt (s : State) (x v : Nat) (yes : Evidence) :=
  Evidence.seal (s.now.dots.length+2) (s.now.dots.length+3) x v (yes.send id)

theorem ReadySeal.make (h : ReadySeal N check L s x v k params C yes no)
    (ok : run N (seed N) moves = some s) (drawn : draw N s base 2 = some u) :
    Valid N check L u (.mem (pt u x) (pt u v)) (sealAt s x v yes) ∧
    Valid N check L u (.neg (.mem (pt u x) (pt u v))) (no.send id) := by
  let b : Batch N := ⟨moves,s,u,base,0,0,ok,drawn,Nat.le_refl _⟩
  have first : b.first = s.now.dots.length+2 := by
    change Minimum.slot (Minimum.start N s base 0) 0 = _
    rw [Minimum.start_slot]
  have hv := (List.getElem?_eq_some_iff.mp h.pivot).choose
  have hx := h.member
  have sa := saturated_run ok
  have sb := saturated_run (drawPlay ok drawn)
  have frozen (r : Nat) : Passage s b.frozen id r := page_pass N s base r
  have cap : Caps N (paidBoard N s base) := caps_run (u := s) ok
  have past : Capped N b.frozen.now := ((cap.inserts 2 base).roofs 1).1
  have pivot := exact_copy (frozen N) past h.pivot rfl
  have m := Passage.of_draw drawn 1
  obtain ⟨pair,_⟩ := b.fresh
  let p : b.Seal u id x v x v :=
    ⟨pair,dot N v k false,pivot,rfl,(frozen N).below hx hv h.edge,
      by rw [first]; omega,by rw [first]; omega,
      sb.refl (m.toGraded.valid hx),sb.refl (m.toGraded.valid hv),m.below hx hv h.edge⟩
  have valid : ∀ i, i < (F.embed C).obj → ZF.push x (coords params) i < s.now.dots.length := by
    intro i hi
    cases i with
    | zero => exact hx
    | succ i => exact Nat.lt_trans (h.early i hi) hv
  have data : Payload p L C params (coords params) :=
    ⟨⟨_,pivot,rfl,h.label⟩,h.width,fun i hi => List.getElem?_range (h.early i hi),
      fun i hi => (frozen N).toGraded.valid (valid i hi)⟩
  have keep := frozen (sourceGrade (F.embed C))
  have arg := h.arg
  unfold instanceAt at arg
  have payload := arg.transport keep sa (frozenSat b) (Extends.refl _)
    (by unfold onBoard actual; rw [grade_close]; exact Nat.le_refl _)
  rw [send_onBoard keep.toGraded sa (frozenSat b) _ _ _ valid] at payload
  have result := Valid.sealedMem p (Extends.refl L) data payload
  rw [first] at result
  have denial := h.denied.transport m sa sb (Extends.refl _) (Nat.le_refl _)
  rw [Body.send,Body.send,send_pt m sa sb hx,send_pt m sa sb hv] at denial
  exact ⟨result,denial⟩

end TimeTravelZF.Aux.Replay.Trigger
