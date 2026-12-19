import TimeTravelZF.BoundaryTIOracleChild
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

open TreeScan.Travel (fst snd)
open TreeScan.Travel
variable {s : Bool} {x y z : Term n}


def Same (k : Nat) (xs ys : List (Term n)) := ∀ i, i < k → xs.getD i .zero = ys.getD i .zero

theorem Same.below {xs ys : List (Term n)} {i j : Nat} (h : Same j xs ys) (le : i ≤ j) :
    Same i xs ys := fun l lt => h l (Nat.lt_of_lt_of_le lt le)

theorem scopeExpr (a : Signed.Term) {xs ys : List (Term n)} (h : Same a.arity xs ys) :
    NumberTerms.expr xs a = NumberTerms.expr ys a := by
  induction a with
  | var i => exact h i (Nat.lt_succ_self _)
  | zero => rfl
  | succ t ih => exact congrArg (Term.unary .succ) (ih h)
  | add l r ih jh | mul l r ih jh =>
    simp only [Signed.Term.arity] at h
    rw [NumberTerms.expr,NumberTerms.expr,ih (h.below (Nat.le_max_left _ _)),jh (h.below (Nat.le_max_right _ _))]

theorem scopeFormula (a : Signed.Formula) {xs ys : List (Term n)} (h : Same a.arity xs ys) :
    NumberTerms.formula xs a = NumberTerms.formula ys a := by
  induction a generalizing n with
  | atom d =>
    cases d <;> simp only [Signed.Formula.arity,Signed.Atom.arity] at h <;>
      simp only [NumberTerms.formula,NumberTerms.atom,scopeExpr _ (h.below (Nat.le_max_left _ _)),
        scopeExpr _ (h.below (Nat.le_max_right _ _))]
  | neg a ih => exact congrArg Formula.neg (ih h)
  | conj l r ih jh =>
    simp only [Signed.Formula.arity] at h
    rw [NumberTerms.formula,NumberTerms.formula,ih (h.below (Nat.le_max_left _ _)),jh (h.below (Nat.le_max_right _ _))]
  | ex a ih =>
    apply congrArg Formula.ex
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have e := h i (by simp only [Signed.Formula.arity]; omega)
      simp only [NumberTerms.under,List.getD,List.getElem?_cons_succ,List.getElem?_map]
      simp only [List.getD] at e
      cases hx : xs[i]? <;> cases hy : ys[i]? <;>
        simp only [hx,hy,Option.map,Option.getD] at e ⊢ <;>
        simpa only [Term.rename_zero] using congrArg (Term.rename Fin.succ) e

theorem scope {xs ys : List (Term n)} (h : Same A.arity xs ys) :
    holds xs s A = holds ys s A := by unfold holds; rw [scopeFormula A h]

end TimeTravelZF.Inaccessible.Induction.Answers
