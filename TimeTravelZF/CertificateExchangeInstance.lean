import TimeTravelZF.CertificateExchangeFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Exchange
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
open Recover (Kind ref small pos shiftLow shiftHigh)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open Walk (Action)
set_option maxHeartbeats 1500000


open TreeScan.Travel (pair fst snd)
open Template (Row)

def atZero (hx : Proof Δ (well (.unary .succ w) x)) (ht : Proof Δ (expression w y)) :
    Proof Δ (law .form (pair w y) .zero x) := by
  have u : Proof Δ (usable (pair w y)) :=
    (mapTwo Expression.valid (pairFields.right w y) (pairFields.left w y)).eqTrans ht
  have eq : Proof Δ (.eq (scope (pair w y) .zero) (.unary .succ w)) :=
    (addZero _).eqTrans (mapOne .succ (pairFields.left w y))
  exact (run localStep .zero x u).conjRight.conjRight.impElim
    ((mapTwo Sentence.valid (.refl _) eq).eqTrans hx)

/-- Moving a closed instance under one more binder also moves the argument.
The slot bound in the original body stays at index zero. -/
def commute (hx : Proof Δ (well (.unary .succ w) x)) (ht : Proof Δ (expression w y)) :
    Proof Δ (.eq (raisedGoal (instanceOf x y))
      (instanceOf (.binary Shift.form x .one) (up y))) := by
  have e := pairFields.right (Γ := Δ) w y
  have l := (Action.instanceEq (Δ := Δ) x y).eqTrans
    (mapThree (Substitution.scanWith Substitution.formulaStep) (.refl _) (.refl _) e.symmEq)
  have r := (Action.instanceEq (Δ := Δ) (.binary Shift.form x .one) (up y)).eqTrans
    (mapThree (Substitution.scanWith Substitution.formulaStep) (.refl _) (.refl _)
      (mapTwo Shift.expr e.symmEq (.refl .zero)))
  exact (mapTwo Shift.form l (.refl .zero)).eqTrans
    ((atZero hx ht).eqTrans r.symmEq)

end TimeTravelZF.Arithmetic.Certificate.Exchange
