import TimeTravelZF.BoardCodes
import TimeTravelZF.ParamCourse
import TimeTravelZF.NumeralProgram

set_option autoImplicit false

/-! Tuple codes append a parameter by putting its value and the previous tuple
code in a node. Reading the previous tuple as an earlier course entry allows
specialization by one more numeral. -/

namespace TimeTravelZF.Coding

/-- Encode the tuple with the last entry at the head of its code list. -/
def tupleCode (xs : List Nat) : Nat :=
  listCode id xs.reverse

@[simp] theorem tupleCode_nil : tupleCode [] = 0 := rfl

@[simp] theorem tupleCode_snoc (xs : List Nat) (n : Nat) :
    tupleCode (xs ++ [n]) = node n (tupleCode xs) := by
  simp [tupleCode, List.reverse_append]

theorem tupleCode_surjective (u : Nat) : ∃ xs, tupleCode xs = u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    cases u with
    | zero => exact ⟨[], rfl⟩
    | succ u =>
      let n := (unpair u).1
      let t := (unpair u).2
      have code : node n t = u + 1 := congrArg Nat.succ (pair_unpair u)
      have earlier : t < u + 1 := code ▸ right_lt_node n t
      obtain ⟨xs, hxs⟩ := ih t earlier
      exact ⟨xs ++ [n], by rw [tupleCode_snoc, hxs, code]⟩

end TimeTravelZF.Coding

namespace TimeTravelZF.ZF.Omega

theorem specialize_append (xs ys : List Nat) (B : Formula) :
    specialize (xs ++ ys) B = specialize ys (specialize xs B) := by
  induction xs generalizing B with
  | nil => rfl
  | cons x xs ih => exact ih (.ex (.conj (numeral x) B))

end TimeTravelZF.ZF.Omega

namespace TimeTravelZF.Arithmetic.Program

open Coding (node tupleCode)
open Schema Stopping
open ZF (Formula)

private def lengthStep : Program 2 :=
  let c : Program 2 := .proj 0
  let tail := (rightCode.apply₁ pred).apply₁ c
  ifZero.apply₃ c (.zero 2) (succ.apply₁ (readTable.apply₃ c (.proj 1) tail))

/-- Count the entries of the encoded tuple. -/
def tupleLength : Program 1 := course lengthStep

private theorem eval_lengthStep_node (n t table : Nat) :
    lengthStep.eval (two (node n t) table) =
      readTable.eval (three (node n t) table t) + 1 := by
  change ifZero.eval (three (node n t) 0
    (readTable.eval (three (node n t) table
      ((rightCode.apply₁ pred).eval (Fin.cases (node n t) Fin.elim0))) + 1)) = _
  rw [eval_ifZero, ite_eq_right (show node n t ≠ 0 from Coding.node_ne_nil n t),
    (eval_fields_node n t).2]

private theorem eval_tupleLength_reverse (xs : List Nat) :
    tupleLength.eval (Fin.cases (tupleCode xs.reverse) Fin.elim0) = xs.reverse.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [List.reverse_cons, Coding.tupleCode_snoc, tupleLength, eval_course, eval_lengthStep_node,
      eval_readTable lengthStep (Coding.right_lt_node n (tupleCode xs.reverse)), ← tupleLength,
      ih, List.length_append, List.length_singleton]

theorem eval_tupleLength (xs : List Nat) :
    tupleLength.eval (Fin.cases (tupleCode xs) Fin.elim0) = xs.length := by
  simpa only [List.reverse_reverse] using eval_tupleLength_reverse xs.reverse

private def specializeStep (numeral : Program 1) : Program 3 :=
  let c : Program 3 := .proj 0
  let last := (leftCode.apply₁ pred).apply₁ c
  let tail := (rightCode.apply₁ pred).apply₁ c
  let body := readTable.apply₃ c (.proj 1) tail
  ifZero.apply₃ c (.proj 2) (exP (conjP (numeral.apply₁ last) body))

private theorem eval_specializeStep_node (numeral : Program 1) (n t table original : Nat)
    {A B : Formula} (hn : numeral.eval (Fin.cases n Fin.elim0) = A.code)
    (ht : readTable.eval (three (node n t) table t) = B.code) :
    (specializeStep numeral).eval (three (node n t) table original) =
      (Formula.ex (.conj A B)).code := by
  let ρ := three (node n t) table original
  let last := (leftCode.apply₁ pred).apply₁ (Program.proj (n := 3) 0)
  let tail := (rightCode.apply₁ pred).apply₁ (Program.proj (n := 3) 0)
  have head : (numeral.apply₁ last).eval ρ = A.code := by
    change numeral.eval (Fin.cases
      ((leftCode.apply₁ pred).eval (Fin.cases (node n t) Fin.elim0)) Fin.elim0) = _
    rw [(eval_fields_node n t).1, hn]
  have body : (readTable.apply₃ (.proj 0) (.proj 1) tail).eval ρ = B.code := by
    change readTable.eval (three (node n t) table
      ((rightCode.apply₁ pred).eval (Fin.cases (node n t) Fin.elim0))) = _
    rw [(eval_fields_node n t).2, ht]
  change ifZero.eval (three (node n t) original
    ((exP (conjP (numeral.apply₁ last) (readTable.apply₃ (.proj 0) (.proj 1) tail))).eval ρ)) = _
  rw [eval_ifZero, ite_eq_right (show node n t ≠ 0 from Coding.node_ne_nil n t)]
  exact eval_exP (eval_conjP head body)

private def specializeTuple (numeral : Program 1) : Program 2 :=
  paramCourse (specializeStep numeral)

private theorem eval_specializeTuple_reverse (numeral : Program 1)
    (hn : ∀ n, numeral.eval (Fin.cases n Fin.elim0) = (ZF.Omega.numeral n).code)
    (B : Formula) (xs : List Nat) :
    (specializeTuple numeral).eval (two (tupleCode xs.reverse) B.code) =
      (ZF.Omega.specialize xs.reverse B).code := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [List.reverse_cons, Coding.tupleCode_snoc, specializeTuple, eval_paramCourse,
      ZF.Omega.specialize_append]
    apply eval_specializeStep_node numeral _ _ _ _ (hn n)
    rw [eval_readTable_param (specializeStep numeral) B.code
      (Coding.right_lt_node n (tupleCode xs.reverse)), ← specializeTuple, ih]

private def encloseTuple (numeral : Program 1) (W : Formula) : Program 2 :=
  exP (conjP (fixedZF 2 W) (specializeTuple numeral))

private theorem eval_encloseTuple (numeral : Program 1)
    (hn : ∀ n, numeral.eval (Fin.cases n Fin.elim0) = (ZF.Omega.numeral n).code)
    (W B : Formula) (xs : List Nat) :
    (encloseTuple numeral W).eval (two (tupleCode xs) B.code) =
      (Formula.ex (.conj W (ZF.Omega.specialize xs B))).code := by
  have body : (specializeTuple numeral).eval (two (tupleCode xs) B.code) =
      (ZF.Omega.specialize xs B).code := by
    simpa only [List.reverse_reverse] using eval_specializeTuple_reverse numeral hn B xs.reverse
  exact eval_exP (eval_conjP (eval_fixedZF W (two (tupleCode xs) B.code)) body)

/-- Supply the tuple of numerals, then bind the least inductive set. -/
def wrapTuple : Program 2 := encloseTuple numeralZF (ZF.Omega.leastInductive 0)

theorem eval_wrapTuple (B : Formula) (xs : List Nat) :
    wrapTuple.eval (two (tupleCode xs) B.code) =
      (Formula.ex (.conj (ZF.Omega.leastInductive 0) (ZF.Omega.specialize xs B))).code :=
  eval_encloseTuple numeralZF eval_numeralZF (ZF.Omega.leastInductive 0) B xs

end TimeTravelZF.Arithmetic.Program
