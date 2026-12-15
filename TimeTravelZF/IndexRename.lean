import TimeTravelZF.PairPrograms
import TimeTravelZF.SetSyntax

set_option autoImplicit false

/-! At depth `d`, indices below `d` are bound. For any other index, subtract the
depth before applying the free-index map and restore it afterwards. -/

namespace TimeTravelZF.Arithmetic.Program

open Stopping (two three)

/-- The original free-index map receives its index and one fixed data argument. -/
def indexMap (s : Program 2) (d b i : Nat) : Nat :=
  if i < d then i else d + s.eval (two (i - d) b)

/-- Compute the index map at the given index, binder depth and data argument. -/
def underBinders (s : Program 2) : Program 3 :=
  let i : Program 3 := .proj 0
  let d : Program 3 := .proj 1
  let b : Program 3 := .proj 2
  ifLt i d i (add.apply₂ d (s.apply₂ (sub.apply₂ i d) b))

theorem eval_underBinders (s : Program 2) (i d b : Nat) :
    (underBinders s).eval (three i d b) = indexMap s d b i := by
  rw [underBinders, eval_ifLt]
  change (if i < d then i else
    add.eval (two d (s.eval (two (sub.eval (two i d)) b)))) = _
  rw [eval_add, eval_sub]
  rfl

theorem indexMap_succ (s : Program 2) (d b : Nat) :
    indexMap s (d + 1) b = ZF.up (indexMap s d b) := by
  funext i
  cases i with
  | zero => simp [indexMap]
  | succ i =>
    rw [ZF.up_succ]
    by_cases h : i < d
    · have under : i + 1 < d + 1 := Nat.succ_lt_succ h
      simp [indexMap, h, under]
    · have free : ¬ i + 1 < d + 1 := by omega
      simp only [indexMap, ite_eq_right free, ite_eq_right h, Nat.succ_sub_succ_eq_sub]
      omega

theorem indexMap_zero (s : Program 2) (b : Nat) :
    indexMap s 0 b = fun i ↦ s.eval (two i b) := by
  funext i
  simp [indexMap]

/-- Shift the index by one. The data argument is unused. -/
def liftIndex : Program 2 :=
  succ.apply₁ (.proj 0)

theorem eval_liftIndex (i b : Nat) : liftIndex.eval (two i b) = i + 1 := rfl

/-- Replace index zero by the data argument, and decrement all other indices. -/
def instantiateIndex : Program 2 :=
  ifZero.apply₃ (.proj 0) (.proj 1) (pred.apply₁ (.proj 0))

theorem eval_instantiateIndex (i b : Nat) :
    instantiateIndex.eval (two i b) = ZF.push b id i := by
  change ifZero.eval (three i b (pred.eval (Fin.cases i Fin.elim0))) = _
  rw [eval_ifZero]
  cases i <;> rfl

end TimeTravelZF.Arithmetic.Program
