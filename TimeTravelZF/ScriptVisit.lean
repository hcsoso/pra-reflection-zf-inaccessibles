import TimeTravelZF.ScriptLog

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script

def cellAt (x : Term n) := Term.unary .pred x
def front (x : Term n) := Term.unary .leftCode (.unary .pred (cellAt x))
def rest (x : Term n) := Term.unary .rightCode (.unary .pred (cellAt x))

variable (f : Program 2)

def openStep (x : Term n) : Proof Δ (.eq (.unary (scriptStep f) x)
    (.ternary .ifZero (cellAt x) x (.binary f (front x) (rest x)))) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  let ys : Fin 1 → Term n := Fin.cases (cellAt x) Fin.elim0
  have a : Proof Δ (.eq (.app .pred xs) (cellAt x)) := .refl _
  have l := (unaryComp (leftCode.apply₁ pred) _ xs a).eqTrans
    (unaryComp .leftCode .pred ys (.refl _))
  have r := (unaryComp (rightCode.apply₁ pred) _ xs a).eqTrans
    (unaryComp .rightCode .pred ys (.refl _))
  exact ternaryComp .ifZero _ (.proj 0) _ xs a (.equation (.proj 0 xs))
    (binaryComp f _ _ xs l r)

def noVisit (j s : Term n) (empty : Proof Δ (.eq (cellAt (stackAt f j s)) .zero)) :
    Proof Δ (.conj (.eq (stackAt f (.unary .succ j) s) (stackAt f j s))
      (.eq (savedLog f (.unary .succ j) s) (savedLog f j s))) :=
  .conjIntro ((runNext f j s).eqTrans (idle f _ empty))
    ((savedNext f j s).eqTrans ((mapThree .ifZero empty (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _)))

def visit (j s : Term n) (live : Proof Δ (Formula.eq (cellAt (stackAt f j s)) .zero).neg) :
    let x := stackAt f j s
    Proof Δ (.conj (.eq (stackAt f (.unary .succ j) s) (.binary f (front x) (rest x)))
      (.eq (savedLog f (.unary .succ j) s) (.binary .nodeCode (front x) (savedLog f j s)))) := by
  have pos := Proof.impElim (zeroCases _) live
  exact .conjIntro ((runNext f j s).eqTrans ((openStep f _).eqTrans
    ((mapThree .ifZero pos (.refl _) (.refl _)).eqTrans (succBranch _ _ _))))
    ((savedNext f j s).eqTrans ((mapThree .ifZero pos (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _)))

def acceptedExpansion {p s j : Term n} (ok : Proof Δ (.eq (stackAt f p s) .one))
    (bound : Proof Δ (lower p (.unary .succ j)))
    (live : Proof Δ (Formula.eq (cellAt (stackAt f j s)) .zero).neg) :
    let x := stackAt f j s
    Proof Δ (Formula.eq (.binary f (front x) (rest x)) .zero).neg := by
  have e := Proof.conjLeft (visit f j s live)
  have positive := noFailure f ok bound
  exact .impIntro (.impElim (PRA.under _ positive) ((PRA.under _ e).eqTrans assumeEq))

def logGoodStep (j s : Term n) (ih : Proof Δ (good (savedLog f j s))) :
    Proof Δ (good (savedLog f (.unary .succ j) s)) := by
  let P := Formula.eq (cellAt (stackAt f j s)) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · have e := Proof.conjRight (noVisit (Δ := P :: Δ) f j s assumeEq)
    exact goodTransport e.symmEq (PRA.under _ ih)
  · have e := Proof.conjRight (visit (Δ := P.neg :: Δ) f j s (.logical (.premise .zero)))
    exact goodTransport e.symmEq (goodCons _ _ (PRA.under _ ih))

def logGood (j s : Term n) : Proof Δ (good (savedLog f j s)) := by
  let A := good (savedLog f (.var 0) (rise s))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,good,savedLog,logged,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,dropRise,Term.subst,Fin.cases_zero]
      exact goodTransport (savedZero f _).symmEq goodNil
    · simp only [A,good,savedLog,logged,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (logGoodStep f _ _ assumeEq)
  simpa only [A,good,savedLog,logged,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim j h

def traceGood (p : Term n) : Proof Δ (good (.unary ZF.ScriptStack.frameTrace p)) :=
  goodTransport (frameTraceEquation p).symmEq (logGood rules _ _)

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
