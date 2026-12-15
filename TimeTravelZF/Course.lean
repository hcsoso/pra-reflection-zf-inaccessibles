import TimeTravelZF.PairPrograms

set_option autoImplicit false

/-! In course-of-values recursion a step receives its index and a table of earlier
outputs. A table node stores the earlier table on the left and the last output
on the right. Recursion on the index builds the table, and lookup discards a
specified number of last entries before reading the remaining last output. -/

namespace TimeTravelZF.Arithmetic.Program

open Coding (node)
open Stopping (two three)

/-- Build the table of results strictly before the input index. -/
def table (step : Program 2) : Program 1 :=
  .recNat (.zero 0) (nodeCode.apply₂ (.proj 1) step)

/-- Evaluate a step at the input index using the whole earlier table. -/
def course (step : Program 2) : Program 1 :=
  step.apply₂ (.proj 0) (table step)

theorem eval_table_zero (step : Program 2) :
    (table step).eval (Fin.cases 0 Fin.elim0) = 0 := rfl

theorem eval_course (step : Program 2) (i : Nat) :
    (course step).eval (Fin.cases i Fin.elim0) =
      step.eval (two i ((table step).eval (Fin.cases i Fin.elim0))) := rfl

theorem eval_table_succ (step : Program 2) (i : Nat) :
    (table step).eval (Fin.cases (i + 1) Fin.elim0) =
      node ((table step).eval (Fin.cases i Fin.elim0))
        ((course step).eval (Fin.cases i Fin.elim0)) := by
  change nodeCode.eval (two ((table step).eval (Fin.cases i Fin.elim0))
    ((course step).eval (Fin.cases i Fin.elim0))) = _
  exact eval_nodeCode _ _

private def iterate (f : Program 1) : Program 2 := .recNat (.proj 0) (f.apply₁ (.proj 1))

private theorem iterate_succ (f : Program 1) (k n : Nat) :
    (iterate f).eval (two (k + 1) n) =
      f.eval (Fin.cases ((iterate f).eval (two k n)) Fin.elim0) := rfl

private theorem iterate_first (f : Program 1) (k n : Nat) :
    (iterate f).eval (two (k + 1) n) =
      (iterate f).eval (two k (f.eval (Fin.cases n Fin.elim0))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ f (k + 1) n, iterate_succ f k (f.eval (Fin.cases n Fin.elim0)), ih]

private def back : Program 2 := iterate (leftCode.apply₁ pred)

private theorem back_node (k x y : Nat) :
    back.eval (two (k + 1) (node x y)) = back.eval (two k x) := by
  unfold back
  rw [iterate_first, (eval_fields_node x y).1]

private theorem back_table (step : Program 2) (i k : Nat) (bound : k ≤ i) :
    back.eval (two k ((table step).eval (Fin.cases i Fin.elim0))) =
      (table step).eval (Fin.cases (i - k) Fin.elim0) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [eval_table_succ, back_node, Nat.succ_sub_succ_eq_sub]
      exact ih i (Nat.le_of_succ_le_succ bound)

/-- The inputs are the table size, its code, and the index to read. The evaluation
equation applies when the index is smaller than the table size. -/
def readTable : Program 3 :=
  let distance := sub.apply₂ (.proj 0) (succ.apply₁ (.proj 2))
  (rightCode.apply₁ pred).apply₁ (back.apply₂ distance (.proj 1))

theorem eval_readTable (step : Program 2) {i j : Nat} (hj : j < i) :
    readTable.eval (three i ((table step).eval (Fin.cases i Fin.elim0)) j) =
      (course step).eval (Fin.cases j Fin.elim0) := by
  change (rightCode.apply₁ pred).eval (Fin.cases
    (back.eval (two (sub.eval (two i (j + 1))) ((table step).eval (Fin.cases i Fin.elim0))))
    Fin.elim0) = _
  rw [eval_sub, back_table step i (i - (j + 1)) (Nat.sub_le _ _)]
  have remaining : i - (i - (j + 1)) = j + 1 := by omega
  rw [remaining, eval_table_succ]
  exact (eval_fields_node _ _).2

end TimeTravelZF.Arithmetic.Program
