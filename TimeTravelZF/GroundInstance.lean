import TimeTravelZF.TupleTransfer
import TimeTravelZF.CalculationSound

/-! Identify the target of checkedInstance with the original signed
syntax after numeral substitution. This checks the order of parameters
and the effect of substitution under every arithmetic binder. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Rows Signed

def closedAtom (σ : Nat → Num) : Atom → Atom
  | .eq a b => .eq (subTerm σ a) (subTerm σ b)
  | .lt a b => .lt (subTerm σ a) (subTerm σ b)

def replace (σ : Nat → Num) : Formula → Formula
  | .atom t => .atom (closedAtom σ t)
  | .neg A => .neg (replace σ A)
  | .conj A B => .conj (replace σ A) (replace σ B)
  | .ex A => .ex (replace (under σ) A)

def includeSigned : Formula → F
  | .atom (.eq a b) => numEq a b
  | .atom (.lt a b) => lt a b
  | .neg A => (includeSigned A).neg
  | .conj A B => conj (includeSigned A) (includeSigned B)
  | .ex A => exN (includeSigned A)

theorem targetEq (A : Formula) (σ : Nat → Num) :
    numeric σ A = includeSigned (replace σ A) := by
  induction A generalizing σ with
  | atom t => cases t <;> rfl
  | _ => simp_all only [numeric, includeSigned, replace]

theorem countEval (v : Nat) (ρ : List Nat) : (count v).eval ρ = v := by
  induction v <;> simp [count, Term.eval, *]

theorem substEval (a : Num) {σ : Nat → Num} {ρ xs : List Nat}
    (h : ∀ i, (σ i).eval ρ = xs.getD i 0) :
    (subTerm σ a).eval ρ = a.eval xs := by
  induction a <;> simp_all only [Term.eval, subTerm]

theorem replaceHolds (A : Formula) {σ : Nat → Num} {ρ xs : List Nat}
    (h : ∀ i, (σ i).eval ρ = xs.getD i 0) :
    (replace σ A).Holds ρ ↔ A.Holds xs := by
  induction A generalizing σ ρ xs with
  | atom t =>
    cases t <;> simp only [replace, closedAtom, Formula.Holds, Atom.test, substEval _ h]
  | neg A ih => exact not_congr (ih h)
  | conj A B l r => exact and_congr (l h) (r h)
  | ex A ih =>
    simp only [replace, Formula.Holds]
    apply exists_congr
    intro v
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact (evalNext (σ i) ρ v).trans (h i)

theorem tupleHolds (A : Formula) (xs ρ : List Nat) :
    (replace (params xs) A).Holds ρ ↔ A.Holds xs :=
  replaceHolds A (fun _ => countEval ..)

theorem numericFits {m k : Nat} (A : Formula) (σ : Nat → Num)
    (scope : A.arity ≤ k) (ok : ∀ i, i < k → width (σ i) ≤ m) :
    (numeric σ A).Fits 0 m := by
  induction A generalizing m k σ with
  | atom t =>
    cases t <;> simp only [Formula.arity, Atom.arity, Nat.max_le] at scope <;>
      exact ⟨Nat.zero_le _, Nat.max_le.mpr ⟨termFits σ ok _ scope.1,termFits σ ok _ scope.2⟩⟩
  | neg A ih => exact ih σ scope ok
  | conj A B l r =>
    simp only [Formula.arity, Nat.max_le] at scope
    have a := l σ scope.1 ok
    have b := r σ scope.2 ok
    exact ⟨Nat.max_le.mpr ⟨a.1,b.1⟩,Nat.max_le.mpr ⟨a.2,b.2⟩⟩
  | ex A ih =>
    simp only [Formula.arity] at scope
    have lifted : ∀ i, i < k+1 → width (under σ i) ≤ m+1 := by
      intro i hi
      cases i with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i => exact widthNext _ (ok i (by omega))
    have a := ih (under σ) (by omega : A.arity ≤ k+1) lifted
    simp only [numeric, Fits, obj, num] at a ⊢
    omega

theorem instanceClosed (A : Formula) (xs : List Nat) (scope : A.arity ≤ xs.length) :
    (instanceFormula A xs).Fits 0 0 :=
  numericFits A _ scope (by intro i _; simp [params, countWidth])

open Arithmetic Arithmetic.Stopping Coding

def checkedSigned (p : Nat) (A : Formula) (xs : List Nat)
    (scope : A.arity ≤ xs.length)
    (ok : Program.checkZF.eval (two p (sentenceCode A xs)) = 1) :
    Der 0 0 [(includeSigned (replace (params xs) A)).neg] := by
  rw [← targetEq]
  exact checkedInstance p A xs scope ok

end TimeTravelZF.Aux.ArithTransfer
