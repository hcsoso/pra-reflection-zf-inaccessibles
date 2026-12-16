import TimeTravelZF.ScriptAcceptance

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script
variable (f : Program 2)

def runZero (s : Term n) : Proof Δ (.eq (.binary (scriptRun f) .zero s) s) := by
  let xs : Fin 1 → Term n := Fin.cases s Fin.elim0
  exact (recBase s (.proj 0) ((scriptStep f).apply₁ (.proj 1))).eqTrans
    (.equation (.proj 0 xs))

def runNext (j s : Term n) : Proof Δ (.eq (.binary (scriptRun f) (.unary .succ j) s)
    (.unary (scriptStep f) (.binary (scriptRun f) j s))) := by
  let xs : Fin 3 → Term n := Fin.cases j (Fin.cases (.binary (scriptRun f) j s) (Fin.cases s Fin.elim0))
  exact (recStep j s (.proj 0) ((scriptStep f).apply₁ (.proj 1))).eqTrans
    (unaryComp (scriptStep f) (.proj 1) xs (.equation (.proj 1 xs)))

def idle (s : Term n) (h : Proof Δ (.eq (.unary .pred s) .zero)) :
    Proof Δ (.eq (.unary (scriptStep f) s) s) := by
  let xs : Fin 1 → Term n := Fin.cases s Fin.elim0
  exact takeZero .pred (.proj 0) _ xs h (.equation (.proj 0 xs))

def runAdd (j s d : Term n) :
    Proof Δ (.eq (.binary (scriptRun f) (.binary .add j d) s)
      (.binary (scriptRun f) d (.binary (scriptRun f) j s))) := by
  let a := Term.binary (scriptRun f) (.binary .add (rise j) (.var 0)) (rise s)
  let b := Term.binary (scriptRun f) (.var 0) (.binary (scriptRun f) (rise j) (rise s))
  have h : Proof Δ ((Formula.eq a b).instantiate d) := by
    refine eqInd a b d ?_ ?_
    · simp only [a,b,Formula.instantiate,Formula.subst,Term.subst_binary,dropRise,Term.subst,
        Fin.cases_zero]
      exact (mapTwo (scriptRun f) (addZero _) (.refl _)).eqTrans (runZero _ _).symmEq
    · simp only [a,b,atSuccessor,Formula.subst,Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact (mapTwo (scriptRun f) (addSucc _ _) (.refl _)).eqTrans
        ((runNext f _ _).eqTrans ((mapOne (scriptStep f) assumeEq).eqTrans (runNext f _ _).symmEq))
  simpa only [a,b,Formula.instantiate,Formula.subst,Term.subst_binary,dropRise,Term.subst,
    Fin.cases_zero] using h

def failedRun (d : Term n) : Proof Δ (.eq (.binary (scriptRun f) d .zero) .zero) := by
  let a := Term.binary (scriptRun f) (.var 0 : Term (n+1)) .zero
  have h : Proof Δ ((Formula.eq a .zero).instantiate d) := by
    refine eqInd a .zero d ?_ ?_
    · simp only [a,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_zero,
        Term.subst,Fin.cases_zero]
      exact runZero _ _
    · simp only [a,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst,
        Fin.cases_zero]
      exact (runNext f _ _).eqTrans ((mapOne (scriptStep f) assumeEq).eqTrans
        (idle f .zero predZero))
  simpa only [a,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_zero,
    Term.subst,Fin.cases_zero] using h

def suffixEnd {p s j : Term n} (ok : Proof Δ (.eq (.binary (scriptRun f) p s) .one))
    (bound : Proof Δ (lower p j)) :
    Proof Δ (.eq (.binary (scriptRun f) (.binary .sub p j) (.binary (scriptRun f) j s)) .one) :=
  (runAdd f _ _ _).symmEq.eqTrans ((mapTwo (scriptRun f) bound (.refl _)).eqTrans ok)

def noFailure {p s j : Term n} (ok : Proof Δ (.eq (.binary (scriptRun f) p s) .one))
    (bound : Proof Δ (lower p j)) :
    Proof Δ (Formula.eq (.binary (scriptRun f) j s) .zero).neg := by
  have e := suffixEnd f ok bound
  refine .impIntro (.impElim (.succNotZero .zero) ?_)
  exact (PRA.under _ e.symmEq).eqTrans ((mapTwo (scriptRun f) (.refl _) assumeEq).eqTrans
    (failedRun f _))

def refutationPrefix (p j : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one))
    (bound : Proof Δ (lower p j)) :
    Proof Δ (Formula.eq (.binary (scriptRun rules) j (firstState p .zero)) .zero).neg :=
  noFailure rules (refutationEnd p ok) bound

def proofPrefix (p a j : Term n) (ok : Proof Δ (.eq (.binary checkZF p a) .one))
    (bound : Proof Δ (lower p j)) :
    Proof Δ (Formula.eq (.binary (scriptRun rules) j (firstState p (denied a))) .zero).neg :=
  noFailure rules (.conjRight (proofEnd p a ok)) bound

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
