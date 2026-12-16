import TimeTravelZF.RootInterval

/-! Use explicit differences to split the two square-pairing branches.
This formulation keeps the induction formula quantifier-free. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def casesOf {P Q R : Formula n} (h : Proof Δ (.imp P.neg Q))
    (l : Proof (P :: Δ) R) (r : Proof (Q :: Δ) R) : Proof Δ R := by
  have left : Proof Δ (.imp P R) := .impIntro l
  have right : Proof Δ (.imp Q R) := .impIntro r
  refine .impElim (.peirce (A := R) (B := .falsum)) (.impIntro ?_)
  have denied : Proof (R.neg :: Δ) R.neg := .logical (.premise .zero)
  have no : Proof (R.neg :: Δ) P.neg :=
    .impIntro (.impElim (PRA.under _ denied) (.impElim (PRA.under _ (PRA.under _ left)) (.logical (.premise .zero))))
  exact .impElim (PRA.under _ right) (.impElim (PRA.under _ h) no)

def nonzero (x : Term n) :=
  Formula.imp (Formula.eq x .zero).neg (.eq x (.unary .succ (.unary .pred x)))

def zeroCases (x : Term n) : Proof Δ (nonzero x) := by
  let A : Formula (n+1) := nonzero (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) ?_ ?_
    · simp only [A, nonzero, Formula.neg, Formula.instantiate, Formula.subst, Term.subst_unary,
        Term.subst_zero, Term.subst, Fin.cases_zero]
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl _)))
    · simp only [A, nonzero, Formula.neg, atSuccessor, Formula.subst, Term.subst_unary,
        Term.subst_zero, Term.subst, Fin.cases_zero]
      exact .impIntro (.impIntro (mapOne .succ (predSucc _).symmEq))
  simpa only [A, nonzero, Formula.neg, Formula.instantiate, Formula.subst, Term.subst_unary,
    Term.subst_zero, Term.subst, Fin.cases_zero] using Proof.allElim x h

def lower (x y : Term n) := Formula.eq (.binary .add y (.binary .sub x y)) x
def upper (x y : Term n) :=
  Formula.eq (.binary .add x (.unary .succ (.unary .pred (.binary .sub y x)))) y
def sides (x y : Term n) := Formula.imp (lower x y).neg (upper x y)

def cancelFirst (x y : Term n) :
    Proof Δ (.eq (.binary .sub (.binary .add x y) x) y) :=
  (mapTwo .sub (addComm x y) (.refl x)).eqTrans (cancelAdd _ _)

def upperOf {x y d : Term n} (h : Proof Δ (.eq (.binary .add x (.unary .succ d)) y)) :
    Proof Δ (upper x y) := by
  have s := (mapTwo .sub h.symmEq (.refl x)).eqTrans (cancelFirst _ _)
  exact (mapTwo .add (.refl x) (mapOne .succ ((mapOne .pred s).eqTrans (predSucc d)))).eqTrans h

def sideStep (x y : Term n) : Proof Δ (.imp (sides x y) (sides x (.unary .succ y))) := by
  refine .impIntro ?_
  have h : Proof (sides x y :: Δ) (sides x y) := .logical (.premise .zero)
  refine casesOf (P := lower x y) (Q := upper x y) h ?_ ?_
  · let Γ := lower x y :: sides x y :: Δ
    let d := Term.binary .sub x y
    have low : Proof Γ (.eq (.binary .add y d) x) := assumeEq
    refine casesOf (P := .eq d .zero) (Q := .eq d (.unary .succ (.unary .pred d)))
      (zeroCases d) ?_ ?_
    · have z : Proof (.eq d .zero :: Γ) (.eq d .zero) := assumeEq
      have e := (PRA.under _ low.symmEq).eqTrans ((mapTwo .add (.refl y) z).eqTrans (addZero y))
      refine .impIntro (PRA.under _ (upperOf (d := .zero) ?_))
      exact (addSucc x .zero).eqTrans (mapOne .succ ((addZero x).eqTrans e))
    · have s : Proof (.eq d (.unary .succ (.unary .pred d)) :: Γ)
          (.eq d (.unary .succ (.unary .pred d))) := assumeEq
      have e := (mapTwo .add (.refl (.unary .succ y)) (subSucc x y)).eqTrans
        ((succAdd y _).eqTrans ((addSucc y _).symmEq.eqTrans
          ((mapTwo .add (.refl y) s.symmEq).eqTrans (PRA.under _ low))))
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ e)))
  · let d := Term.unary .succ (.unary .pred (.binary .sub y x))
    have up : Proof (upper x y :: sides x y :: Δ) (.eq (.binary .add x d) y) := assumeEq
    exact .impIntro (PRA.under _ (upperOf ((addSucc x d).eqTrans (mapOne .succ up))))

def compare (x y : Term n) : Proof Δ (sides x y) := by
  let A := sides (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) ?_ ?_
    · simp only [A, sides, lower, upper, Formula.neg, Formula.instantiate, Formula.subst,
        Term.subst_unary, Term.subst_binary, dropRise, Term.subst, Fin.cases_zero]
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero))
        ((zeroAdd _).eqTrans (subZero _))))
    · simp only [A, sides, lower, upper, Formula.neg, atSuccessor, Formula.subst,
        Term.subst_unary, Term.subst_binary, stepRise, Term.subst, Fin.cases_zero]
      exact sideStep _ _
  simpa only [A, sides, lower, upper, Formula.neg, Formula.instantiate, Formula.subst,
    Term.subst_unary, Term.subst_binary, dropRise, Term.subst, Fin.cases_zero] using Proof.allElim y h

end TimeTravelZF.Aux.Replay.Numeric.Internal
