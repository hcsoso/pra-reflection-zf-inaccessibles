import TimeTravelZF.DrawPlans

/-! The program works from the board before the draws. The bank witness
is the width after the first draw, which is six more than the old width. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Plans

variable {P : List Site} {N pc : Nat} {z u : Config} {Γ : Ctx} {w : Frame}
  {xs : Slots} {batch : List Move}

theorem common_block {i j : Nat} (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof (.commonRoof i j) Γ w xs pc)
    (h : makeCommon P N z Γ xs i j = some u) (ext : u.history = z.history ++ batch) :
    (prepared commonPlan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [makeCommon, bind, Option.bind_eq_some_iff] at h
  obtain ⟨s,hs,finishOk⟩ := h
  rw [eval_prepared _ _ ok hc, eval_commonPlan]
  refine eval_finish ?_ finishOk ext
  simp only [run, step, hs, Option.bind_some]

theorem bank_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof .bankExists Γ w xs pc)
    (h : makeBank P N z Γ xs = some u) (ext : u.history = z.history ++ batch) :
    (prepared bankPlan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [makeBank, bind, Option.bind_eq_some_iff] at h
  obtain ⟨s,hs,v,hv,finishOk⟩ := h
  have width : s.now.dots.length = z.board.now.dots.length + 6 := by
    have eq := width_step (m := .draw (retained N (seed N) z.history 0) 3)
      (N := N) (s := z.board) (u := s) hs 0
    simpa only [growth, nextSlot, id_eq, Nat.add_zero] using eq
  rw [width] at finishOk
  rw [eval_prepared _ _ ok hc, eval_bankPlan]
  refine eval_finish ?_ finishOk ext
  simp only [run, step, hs, hv, Option.bind_some]

theorem supply_block {b : Nat} {q : Num} (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof (.bankSupply b q) Γ w xs pc)
    (h : makeSupply P N z Γ w xs b q = some u) (ext : u.history = z.history ++ batch) :
    (prepared supplyPlan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [makeSupply, bind, Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,rest⟩ := h
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨s,hs,finishOk⟩ := rest
  rw [eval_prepared _ _ ok hc, eval_supplyPlan N z Γ w xs b q hp]
  refine eval_finish ?_ finishOk ext
  simp only [run, step, hs, Option.bind_some]

end TimeTravelZF.Aux.Replay.Numeric
