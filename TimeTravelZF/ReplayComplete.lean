import TimeTravelZF.MinimumCall

/-! All instructions are now fixed Lean functions. This file proves
the finite-prefix assertion in Lean. Realizing the functions by codes
and deriving the assertion in PRA are separate obligations. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game Arithmetic Arithmetic.Stopping Coding Prefixes

def handler : Handler := withTriggers (Reg.handle Least.handle)

theorem replay_progress {d : Tree} {N : Nat} (prg : ProgramOK (cutTable d) N) :
    Remaining handler (Least.tests N) d N :=
  Reg.remaining_minimum prg fun _ h pending => Least.handle_correct prg h pending

def budget (p : Nat) := ((compiled p).map cutBudget).getD 1
def strategy := stream handler

theorem budget_positive (p : Nat) : 0 < budget p := by
  unfold budget
  cases compiled p with
  | none => exact Nat.zero_lt_succ _
  | some d =>
    change 0 < cutBudget d
    unfold cutBudget
    omega

theorem prefixes_at {p N : Nat} (ok : ZF.ContradictionZF p = true)
    (sufficient : budget p ≤ N) (i : Nat) :
    Legal N (first (strategy N p) i) := by
  have checked := (Program.eval_refuteZF p).mpr ok
  obtain ⟨d,code,init⟩ := compiled_start p checked
  rw [budget,code] at sufficient
  exact allPrefixes checked code sufficient (replay_progress (init N sufficient).2.1) i

theorem finite_prefixes {p : Nat} (ok : ZF.ContradictionZF p = true) (i : Nat) :
    Legal (budget p) (first (strategy (budget p) p) i) :=
  prefixes_at ok (Nat.le_refl _) i

theorem script_prefixes (d : ZF.Script) (ok : d.contradiction = true) (i : Nat) :
    Legal (budget d.code) (first (strategy (budget d.code) d.code) i) :=
  finite_prefixes (ZF.contradictionZF_iff.mpr ⟨d,rfl,ok⟩) i

theorem consistency_of_schedule
    (stops : ∀ p, StopAt (Legal (budget p)) (strategy (budget p) p)) :
    conZF.Holds Fin.elim0 := by
  rw [conZF_iff]
  rintro ⟨d,ok⟩
  obtain ⟨i,bad⟩ := stops d.code
  exact bad (script_prefixes d ok i)

/-- This conditional semantic consequence requires only numerical
realization of the moves. There is no residual instruction hypothesis. -/
theorem consistency_of_implementation (f : Program 3)
    (implements : ∀ N p i, f.eval (three N p i) = (strategy N p i).code)
    (stops : (stop (onHistories boardMoves.legal) f).Holds Fin.elim0) :
    conZF.Holds Fin.elim0 :=
  consistency_of_schedule fun p =>
    (stream_correct f strategy implements).mp stops (budget p) p (budget_positive p)

end TimeTravelZF.Aux.Replay
