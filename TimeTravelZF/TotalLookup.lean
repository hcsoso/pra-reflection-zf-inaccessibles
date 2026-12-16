import TimeTravelZF.ScopeBounds

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

/-- A list of bindings is read as a total function. Zero is an actual
board coordinate, so even an empty list requires an inhabited board. -/
def get (t i : Term n) := Term.binary getDefault t i

def read (t i : Term n) :
    Proof Δ (.eq (get t i) (.unary .pred (.binary Lists.lookup t i))) :=
  unaryComp .pred Lists.lookup (Fin.cases t (Fin.cases i Fin.elim0)) (.refl _)

def first (x t : Term n) : Proof Δ (.eq (get (push x t) .zero) x) :=
  (read _ _).eqTrans ((mapOne .pred (lookupFirst x t)).eqTrans (predSucc _))

def next (x t i : Term n) :
    Proof Δ (.eq (get (push x t) (.unary .succ i)) (get t i)) :=
  (read _ _).eqTrans ((mapOne .pred (lookupSame (dropCons i x t))).eqTrans (read _ _).symmEq)

def popZero : Proof Δ (.eq (pop .zero) .zero) := zeroBranch _ _

def dropEmpty (i : Term n) : Proof Δ (.eq (.binary Lists.drop i .zero) .zero) := by
  let l : Term (n+1) := .binary Lists.drop (.var 0) .zero
  have h : Proof Δ ((Formula.eq l .zero).instantiate i) := by
    refine eqInd l .zero i ?_ ?_
    · simp only [l, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero,
        Term.subst, Fin.cases_zero]
      exact dropZero _
    · simp only [l, atSuccessor, Formula.subst, Term.subst_binary, Term.subst_zero,
        Term.subst, Fin.cases_zero]
      exact (dropNext _ _).eqTrans ((popMap assumeEq).eqTrans popZero)
  simpa only [l, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero,
    Term.subst, Fin.cases_zero] using h

def atSuffix (z : Proof Δ (.eq (.binary Lists.drop i t) .zero)) :
    Proof Δ (.eq (get t i) .zero) := by
  have h := (lookupOpen t i (Δ := Δ)).eqTrans
    ((mapThree .ifZero z (.refl _) (.refl _)).eqTrans (zeroBranch _ _))
  exact (read _ _).eqTrans ((mapOne .pred h).eqTrans predZero)

def empty (i : Term n) : Proof Δ (.eq (get .zero i) .zero) :=
  atSuffix (dropEmpty i)

def atCons (e : Proof Δ (.eq (.binary Lists.drop i t) (push x y))) :
    Proof Δ (.eq (get t i) x) :=
  (read _ _).eqTrans ((mapOne .pred (lookupSame (e.eqTrans (dropZero _).symmEq))).eqTrans
    ((read _ _).symmEq.eqTrans (first _ _)))

def onList (t : Term n) {R : Formula n}
    (nil : Proof (.eq t .zero :: Δ) R)
    (cons : Proof (nonzeroTerm t :: Δ) R) : Proof Δ R :=
  casesOf (P := .eq t .zero) (Q := nonzeroTerm t) (.impIntro (.logical (.premise .zero))) nil cons

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
