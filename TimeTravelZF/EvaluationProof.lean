import TimeTravelZF.Reflection

/-!
# Closed numeral computations as object deductions

The constructor recurses on program syntax. For a primitive recursion it builds one
deduction for each counter value through the requested input. Equality replacement
normalizes the arguments of a composite application one slot at a time. All the results
are proof objects of PRA, without a truth or computation rule added to that system.

This is a Lean constructor of derivations. It does not assert that a universal evaluator
for primitive recursive programs is primitive recursive. Coding the proof constructor
for each fixed program and checking the codes in PRA are separate questions.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.PRA

open PRLogic

variable {m n : Nat}

namespace Proof

private theorem cancelLift (a b : Term n) :
    (a.rename Fin.succ).subst (Fin.cases b Term.var) = a := by
  have ids : (Fin.cases b Term.var : Fin (n + 1) → Term n) ∘ Fin.succ = Term.var := by
    funext i
    rfl
  rw [Term.subst_rename, ids, Term.subst_var]

variable {Δ : List (Formula n)}

private theorem transMatrix (a b : Term n) :
    (Formula.eq (a.rename Fin.succ) (.var 0)).instantiate b = .eq a b := by
  simp only [Formula.instantiate, Formula.subst, Term.subst, cancelLift, Fin.cases_zero]

/-- Transitivity from a single application of equality replacement. -/
def eqTrans {a b c : Term n} (ab : Proof Δ (.eq a b)) (bc : Proof Δ (.eq b c)) :
    Proof Δ (.eq a c) := by
  rw [← transMatrix a c]
  apply Proof.replace _ bc
  rw [transMatrix]
  exact ab

/-- The first `k` slots have already been changed. -/
private def partialArgs (xs ys : Fin m → Term n) (k : Nat) (i : Fin m) : Term n :=
  if i.val < k then ys i else xs i

private def matrix (a : Term n) (f : Program m) (xs ys : Fin m → Term n) (k : Fin m) :
    Formula (n + 1) :=
  .eq (a.rename Fin.succ) (.app f (fun i ↦
    if i = k then .var 0 else (partialArgs xs ys k.val i).rename Fin.succ))

private theorem matrix_at (a : Term n) (f : Program m) (xs ys : Fin m → Term n)
    (k : Fin m) (t : Term n) :
    (matrix a f xs ys k).instantiate t =
      .eq a (.app f (fun i ↦ if i = k then t else partialArgs xs ys k.val i)) := by
  simp only [matrix, Formula.instantiate, Formula.subst, Term.subst, cancelLift]
  apply congrArg (Formula.eq a)
  apply congrArg (Term.app f)
  funext i
  by_cases h : i = k <;> simp only [h, ite_true, ite_false, Term.subst, Fin.cases_zero, cancelLift]

private theorem matrix_before (a : Term n) (f : Program m) (xs ys : Fin m → Term n)
    (k : Fin m) :
    (matrix a f xs ys k).instantiate (xs k) = .eq a (.app f (partialArgs xs ys k.val)) := by
  rw [matrix_at]
  apply congrArg (Formula.eq a)
  apply congrArg (Term.app f)
  funext i
  by_cases h : i = k <;> simp [h, partialArgs]

private theorem matrix_after (a : Term n) (f : Program m) (xs ys : Fin m → Term n)
    (k : Fin m) :
    (matrix a f xs ys k).instantiate (ys k) =
      .eq a (.app f (partialArgs xs ys (k.val + 1))) := by
  rw [matrix_at]
  apply congrArg (Formula.eq a)
  apply congrArg (Term.app f)
  funext i
  by_cases h : i = k
  · simp [h, partialArgs]
  · have ne : i.val ≠ k.val := fun e ↦ h (Fin.ext e)
    have same : i.val < k.val + 1 ↔ i.val < k.val := by omega
    simp [h, partialArgs, same]

/-- Substitute object equalities in an arbitrary application on the right of an equation. -/
def replaceArgs {a : Term n} {f : Program m} {xs ys : Fin m → Term n}
    (p : Proof Δ (.eq a (.app f xs))) (q : ∀ i, Proof Δ (.eq (xs i) (ys i))) :
    Proof Δ (.eq a (.app f ys)) := by
  have stages (k : Nat) (hk : k ≤ m) : Proof Δ (.eq a (.app f (partialArgs xs ys k))) := by
    induction k with
    | zero =>
      have e : partialArgs xs ys 0 = xs := by funext i; simp [partialArgs]
      rw [e]
      exact p
    | succ k ih =>
      let i : Fin m := ⟨k, hk⟩
      rw [← matrix_after a f xs ys i]
      apply Proof.replace _ (q i)
      rw [matrix_before]
      exact ih (Nat.le_of_succ_le hk)
  have e : partialArgs xs ys m = ys := by funext i; simp [partialArgs, i.isLt]
  have doneProof := stages m (Nat.le_refl _)
  rw [e] at doneProof
  exact doneProof

end Proof

namespace Evaluation

def tuple (xs : Fin m → Nat) (i : Fin m) : Term 0 := .numeral (xs i)

abbrev Evaluates (f : Program m) :=
  ∀ xs : Fin m → Nat, Proof [] (.eq (.app f (tuple xs)) (.numeral (f.eval xs)))

abbrev EvaluatesArgs (gs : Arguments n m) :=
  ∀ (xs : Fin n → Nat) (i : Fin m),
    Proof [] (.eq (argumentTerms (tuple xs) gs i) (.numeral (gs.eval xs i)))

private def successor : Evaluates .succ := by
  intro xs
  have e : tuple xs = Fin.cases (.numeral (xs 0)) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [e]
  exact .refl _

private def compose (f : Program m) (gs : Arguments n m)
    (outer : Evaluates f) (inner : EvaluatesArgs gs) : Evaluates (.comp f gs) :=
  fun xs ↦ Proof.eqTrans
    (Proof.replaceArgs (ys := tuple (gs.eval xs)) (.equation (.comp f gs (tuple xs))) (inner xs))
    (outer (gs.eval xs))

private def counter (base : Program n) (step : Program (n + 2))
    (xs : Fin n → Nat) (k : Nat) : Nat :=
  Nat.rec (base.eval xs)
    (fun i last ↦ step.eval (Fin.cases i (Fin.cases last xs))) k

/-- The previous value is argument 1. The predecessor in slot 0 and the parameters
in the remaining slots are already numerals. -/
private def atCounter (base : Program n) (step : Program (n + 2))
    (hb : Evaluates base) (hs : Evaluates step) (xs : Fin n → Nat) (k : Nat) :
    Proof [] (.eq (.app (.recNat base step) (Fin.cases (.numeral k) (tuple xs)))
      (.numeral (counter base step xs k))) := by
  induction k with
  | zero => exact Proof.eqTrans (.equation (.recZero base step (tuple xs))) (hb xs)
  | succ k ih =>
    let args : Fin (n + 2) → Nat := Fin.cases k (Fin.cases (counter base step xs k) xs)
    let old : Term 0 := .app (.recNat base step) (Fin.cases (.numeral k) (tuple xs))
    let start : Fin (n + 2) → Term 0 := Fin.cases (.numeral k) (Fin.cases old (tuple xs))
    have slots (i : Fin (n + 2)) : Proof [] (.eq (start i) (tuple args i)) := by
      refine Fin.cases (.refl _) (fun j ↦ ?_) i
      exact Fin.cases ih (fun _ ↦ .refl _) j
    exact Proof.eqTrans
      (Proof.replaceArgs (.equation (.recSucc base step (tuple xs) (.numeral k))) slots)
      (hs args)

private def recursion (base : Program n) (step : Program (n + 2))
    (hb : Evaluates base) (hs : Evaluates step) : Evaluates (.recNat base step) := by
  intro xs
  let tail := fun i : Fin n ↦ xs i.succ
  have e : tuple xs = Fin.cases (.numeral (xs 0)) (tuple tail) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [e]
  exact atCounter base step hb hs tail (xs 0)

mutual

  /-- Structural recursion on the given program, with no object-level evaluation oracle. -/
  def program : {m : Nat} → (f : Program m) → Evaluates f
    | _, .zero _ => fun xs ↦ .equation (.zero (tuple xs))
    | _, .succ => successor
    | _, .proj i => fun xs ↦ .equation (.proj i (tuple xs))
    | _, .comp f gs => compose f gs (program f) (arguments gs)
    | _, .recNat base step => recursion base step (program base) (program step)

  def arguments : {n m : Nat} → (gs : Arguments n m) → EvaluatesArgs gs
    | _, _, .nil => fun _ i ↦ Fin.elim0 i
    | _, _, .cons f gs => fun xs i ↦ Fin.cases (program f xs) (arguments gs xs) i

end

end Evaluation

/-- For any given program and tuple, construct its closed evaluation deduction in PRA. -/
def evaluationProof (f : Program m) (xs : Fin m → Nat) :
    Proof (n := 0) [] (.eq (.app f (fun i ↦ Term.numeral (xs i))) (.numeral (f.eval xs))) :=
  Evaluation.program f xs

end TimeTravelZF.Arithmetic.PRA
