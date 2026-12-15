import TimeTravelZF.Course

set_option autoImplicit false

/-! Course-of-values recursion can carry a fixed numerical parameter through every
step. For each parameter value the table agrees with the ordinary course table
whose step has that parameter built in, so the same lookup program applies. -/

namespace TimeTravelZF.Arithmetic.Program

open Coding (node)
open Stopping (two three)

/-- Build the table before the input index, passing the second input to every step. -/
def paramTable (step : Program 3) : Program 2 :=
  .recNat (.zero 1) (nodeCode.apply₂ (.proj 1) step)

/-- Compute the output at the input index and fixed parameter. -/
def paramCourse (step : Program 3) : Program 2 :=
  step.apply₃ (.proj 0) (paramTable step) (.proj 1)

theorem eval_paramTable_zero (step : Program 3) (p : Nat) :
    (paramTable step).eval (two 0 p) = 0 := rfl

theorem eval_paramCourse (step : Program 3) (i p : Nat) :
    (paramCourse step).eval (two i p) =
      step.eval (three i ((paramTable step).eval (two i p)) p) := rfl

theorem eval_paramTable_succ (step : Program 3) (i p : Nat) :
    (paramTable step).eval (two (i + 1) p) =
      node ((paramTable step).eval (two i p)) ((paramCourse step).eval (two i p)) := by
  change nodeCode.eval (two ((paramTable step).eval (two i p))
    ((paramCourse step).eval (two i p))) = _
  exact eval_nodeCode _ _

private def literal : Nat → Program 2
  | 0 => .zero 2
  | p + 1 => succ.apply₁ (literal p)

private theorem eval_literal (p : Nat) (ρ : Fin 2 → Nat) : (literal p).eval ρ = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change ((literal p).eval ρ).succ = p.succ
    rw [ih]

private def fixParameter (step : Program 3) (p : Nat) : Program 2 :=
  step.apply₃ (.proj 0) (.proj 1) (literal p)

private theorem eval_fixParameter (step : Program 3) (i t p : Nat) :
    (fixParameter step p).eval (two i t) = step.eval (three i t p) := by
  change step.eval (three i t ((literal p).eval (two i t))) = _
  rw [eval_literal]

private theorem paramTable_eq_table (step : Program 3) (i p : Nat) :
    (paramTable step).eval (two i p) =
      (table (fixParameter step p)).eval (Fin.cases i Fin.elim0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [eval_paramTable_succ, eval_table_succ, eval_paramCourse, eval_course, eval_fixParameter, ih]

private theorem paramCourse_eq_course (step : Program 3) (i p : Nat) :
    (paramCourse step).eval (two i p) =
      (course (fixParameter step p)).eval (Fin.cases i Fin.elim0) := by
  rw [eval_paramCourse, eval_course, eval_fixParameter, paramTable_eq_table]

/-- At any earlier index the existing reader retrieves the output for the same parameter. -/
theorem eval_readTable_param (step : Program 3) (p : Nat) {i j : Nat} (hj : j < i) :
    readTable.eval (three i ((paramTable step).eval (two i p)) j) =
      (paramCourse step).eval (two j p) := by
  rw [paramTable_eq_table, paramCourse_eq_course]
  exact eval_readTable (fixParameter step p) hj

end TimeTravelZF.Arithmetic.Program
