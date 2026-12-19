import TimeTravelZF.BoundaryTIInduction
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Answers
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
variable {A B : Signed.Formula} {q r : Term n}

theorem substExpr (σ : Fin n → Term m) (xs : List (Term n)) (a : Signed.Term) :
    (NumberTerms.expr xs a).subst σ = NumberTerms.expr (xs.map (Term.subst σ)) a := by
  induction a with
  | var i =>
    simp only [NumberTerms.expr,List.getD,List.getElem?_map]
    cases xs[i]? <;> simp
  | zero => exact Term.subst_zero _
  | succ a ih => simp only [NumberTerms.expr,Term.subst_unary,ih]
  | add a b ih jh | mul a b ih jh => simp only [NumberTerms.expr,Term.subst_binary,ih,jh]

theorem substAtom (σ : Fin n → Term m) (xs : List (Term n)) (a : Signed.Atom) :
    (NumberTerms.atom xs a).subst σ = NumberTerms.atom (xs.map (Term.subst σ)) a := by
  cases a <;> simp only [NumberTerms.atom,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_zero,substExpr]

theorem mapUnder (σ : Fin n → Term m) (xs : List (Term n)) :
    (NumberTerms.under xs).map (Term.subst (Specialize.lift σ)) =
      NumberTerms.under (xs.map (Term.subst σ)) := by
  simp only [NumberTerms.under,List.map_cons,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  change (t.rename Fin.succ).subst (Specialize.lift σ) = (t.subst σ).rename Fin.succ
  rw [Term.subst_rename,Specialize.renameAfter]
  rfl

theorem substFormula (σ : Fin n → Term m) (xs : List (Term n)) (a : Signed.Formula) :
    (NumberTerms.formula xs a).subst σ = NumberTerms.formula (xs.map (Term.subst σ)) a := by
  induction a generalizing n m with
  | atom d => exact substAtom σ xs d
  | neg a ih => simp only [NumberTerms.formula,Formula.neg,Formula.subst,ih]
  | conj a b ih jh => simp only [NumberTerms.formula,Formula.subst,ih,jh]
  | ex a ih =>
    exact congrArg Formula.ex ((ih (Specialize.lift σ) (NumberTerms.under xs)).trans
      (congrArg (fun l => NumberTerms.formula l a) (mapUnder σ xs)))

theorem openChild (xs : List (Term n)) (t : Term n) (a : Signed.Formula) :
    (NumberTerms.formula (NumberTerms.under xs) a).instantiate t =
      NumberTerms.formula (t :: xs) a := by
  unfold Formula.instantiate
  rw [substFormula]
  simp only [NumberTerms.under,List.map_cons,List.map_map,Function.comp_def,Term.subst_rename,
    Term.subst,Fin.cases_zero]
  congr 2
  simp [Term.subst_var]

def holds (xs : List (Term n)) (positive : Bool) (A : Signed.Formula) :=
  if positive then NumberTerms.formula xs A else (NumberTerms.formula xs A).neg

/-- The challenger supplies q in the universal case. The reply r
encodes a choice of failed conjunct or a numerical witness. All
other steps accept the dummy reply zero. -/
def reply (xs : List (Term n)) (q r : Term n) : Bool → Signed.Formula → Formula n
  | s, .atom d => holds xs s (.atom d)
  | s, .neg a => holds xs (!s) a
  | true, .conj a b => .conj (holds xs true a) (holds xs true b)
  | false, .conj a b =>
    .conj (.imp (.eq r .zero) (holds xs false a))
      (.imp (Formula.eq r .zero).neg (holds xs false b))
  | true, .ex a => holds (r :: xs) true a
  | false, .ex a => holds (q :: xs) false a

end TimeTravelZF.Inaccessible.Induction.Answers
