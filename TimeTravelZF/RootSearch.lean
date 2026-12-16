import TimeTravelZF.SquareArithmetic

/-! Search stops changing once the next square exceeds the input.
The excess is given as a term, so the step can use the successor
branch of the conditional directly. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

def subBound (x y : Term n) : Proof Δ (.eq (.binary .sub x (.binary .add x y)) .zero) := by
  let l : Term (n+1) := (.binary .sub (.var 0) (.binary .add (.var 0) (rise y)))
  let r : Term (n+1) := .zero
  have h : Proof Δ ((Formula.eq l r).instantiate x) := by
    refine eqInd l r x ?_ ?_
    · simp only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero]
      exact zeroSub _
    · simp only [l, r, atSuccessor, stepRise, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero]
      exact (mapTwo .sub (.refl _) (succAdd _ _)).eqTrans
        ((subBoth _ _).eqTrans assumeEq)
  simpa only [l, r, Formula.instantiate, dropRise, Formula.subst, Term.subst_binary, Term.subst_zero, Term.subst, Fin.cases_zero] using h

def sqExtra (x : Term n) : Proof Δ (.eq (.binary .add (.binary .mul x (.unary .pred x)) x) (.binary .mul x x)) := by
  let l : Term (n+1) := (.binary .add (.binary .mul (.var 0) (.unary .pred (.var 0))) (.var 0))
  let r : Term (n+1) := (.binary .mul (.var 0) (.var 0))
  have h : Proof Δ ((Formula.eq l r).instantiate x) := by
    refine eqInd l r x ?_ ?_
    · simp only [l, r, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (addZero _).eqTrans ((zeroMul _).eqTrans (zeroMul _).symmEq)
    · simp only [l, r, atSuccessor, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero]
      exact (mapTwo .add (mapTwo .mul (.refl _) (predSucc _)) (.refl _)).eqTrans
        (mulSucc _ _).symmEq
  simpa only [l, r, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_unary, Term.subst, Fin.cases_zero] using h

def searchP := Program.recNat (.zero 1) searchStep

def searchNext (i a : Term n) :
    Proof Δ (.eq (.binary searchP (.unary .succ i) a)
      (.ternary .ifZero (.binary .sub (sq (.unary .succ i)) a)
        (.unary .succ i) (.binary searchP i a))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary searchP i a) (Fin.cases a Fin.elim0))
  let v := succ.apply₁ (.proj 0 : Program 3)
  have hv : Proof Δ (.eq (.app v xs) (.unary .succ i)) :=
    unaryComp .succ (.proj 0) xs (.equation (.proj 0 xs))
  exact (recStep i a (.zero 1) searchStep).eqTrans
    (ternaryComp .ifZero _ v (.proj 1) xs (binaryComp .sub _ (.proj 2) xs
      (binaryComp .mul v v xs hv hv) (.equation (.proj 2 xs))) hv (.equation (.proj 1 xs)))

def searchStart (x b : Term n) :
    Proof Δ (.eq (.binary searchP x (.binary .add (sq x) b)) x) := by
  let i : Term (n+1) := .var 0
  let l := Term.binary searchP i (.binary .add (sq i) (rise b))
  have h : Proof Δ ((Formula.eq l i).instantiate x) := by
    refine eqInd l i x ?_ ?_
    · simp only [l, i, sq, Formula.instantiate, Formula.subst, Term.subst_binary, dropRise,
        Term.subst, Fin.cases_zero]
      exact nilBase _ searchStep
    · simp only [l, i, sq, atSuccessor, Formula.subst, Term.subst_binary, stepRise,
        Term.subst, Fin.cases_zero]
      exact (searchNext _ _).eqTrans ((mapThree .ifZero (subBound _ _) (.refl _) (.refl _)).eqTrans
        (zeroBranch _ _))
  simpa only [l, i, sq, Formula.instantiate, Formula.subst, Term.subst_binary, dropRise,
    Term.subst, Fin.cases_zero] using h

def excess (x d r : Term n) :=
  Term.binary .add r (squareExtra (.unary .succ x) d)

def squareAbove (x b r d : Term n)
    (pad : Proof Δ (.eq (.binary .add b r) (.binary .add x x))) :
    Proof Δ (.eq (sq (.unary .succ (.binary .add x d)))
      (.binary .add (.unary .succ (excess x d r)) (.binary .add (sq x) b))) := by
  let e := squareExtra (.unary .succ x) d
  let a := Term.binary .add (sq x) b
  have top : Proof Δ (.eq (sq (.unary .succ x)) (.unary .succ (.binary .add a r))) :=
    (squareNext x).eqTrans (mapOne .succ ((mapTwo .add (.refl _) pad.symmEq).eqTrans
      (addAssoc _ _ _).symmEq))
  have s := (succAdd (Δ := Δ) x d).symmEq
  exact (mapTwo .mul s s).eqTrans ((squareSum _ _).eqTrans
    ((mapTwo .add top (.refl e)).eqTrans ((succAdd _ _).eqTrans
      ((mapOne .succ ((addAssoc a r e).eqTrans (addComm _ _))).eqTrans
        (succAdd _ _).symmEq))))

def searchStay (x b r d : Term n)
    (pad : Proof Δ (.eq (.binary .add b r) (.binary .add x x))) :
    let a := Term.binary .add (sq x) b
    Proof Δ (.eq (.binary searchP (.unary .succ (.binary .add x d)) a)
      (.binary searchP (.binary .add x d) a)) := by
  let a := Term.binary .add (sq x) b
  have gap := (mapTwo .sub (squareAbove x b r d pad) (.refl a)).eqTrans (cancelAdd _ _)
  exact (searchNext _ _).eqTrans
    ((mapThree .ifZero gap (.refl _) (.refl _)).eqTrans (succBranch _ _ _))

end TimeTravelZF.Aux.Replay.Numeric.Internal
