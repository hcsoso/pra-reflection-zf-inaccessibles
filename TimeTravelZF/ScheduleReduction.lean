import TimeTravelZF.ScheduleEquations

/-! A one-block implementation only has to be correct in reachable
situations at the prescribed budget. Invalid proofs and insufficient
budgets need no comparison with the high-level simulator. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Stopping Coding Game Prefixes

variable {boot : Program 2} {emit : Program 3} {ann : Config → Nat}
    {N p : Nat} {d : Tree}

theorem scheduled_prefix (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1)
    (code : compiled p = some d) (bound : cutBudget d ≤ N)
    (impl : Local boot emit ann N p d) (i : Nat) :
    boardMoves.legal.eval (two N ((history .nodeCode (schedule boot emit)).eval (three i N p))) = 1 := by
  rw [eval_history _ N p (strategy N p) (eval_schedule ok code bound impl),
    legal_correct,legalCode_code]
  have sufficient : budget p ≤ N := by rw [budget,code]; exact bound
  exact prefixes_at ((Program.eval_refuteZF p).mp ok) sufficient i

theorem consistency_of_local
    (impl : ∀ p d, Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1 →
      compiled p = some d → Local boot emit ann (cutBudget d) p d)
    (stops : (stop (onHistories boardMoves.legal) (schedule boot emit)).Holds Fin.elim0) :
    conZF.Holds Fin.elim0 := by
  rw [conZF_iff]
  rintro ⟨proof,accepted⟩
  have ok := (Program.eval_refuteZF_iff proof.code).mpr ⟨proof,rfl,accepted⟩
  obtain ⟨tree,code,initOK⟩ := compiled_start proof.code ok
  have pos := (initOK _ (Nat.le_refl _)).1
  obtain ⟨i,bad⟩ := (stop_correct _).mp stops proof.code (cutBudget tree - 1)
  rw [Nat.sub_add_cancel pos] at bad
  exact bad ((legal_correct _ _).mp (scheduled_prefix ok code (Nat.le_refl _)
    (impl _ _ ok code) i))

end TimeTravelZF.Aux.Replay.Numeric
