import TimeTravelZF.CertificateMatchingAction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open Walk (Action)
open AnswerCode.Route.Service (upAction)

set_option linter.unusedSimpArgs false in
/-- The same runtime slot count can be used after a binder is crossed.
Only the two input expressions have to move. -/
def act (r : Action n) (d x y i : Term n) : Proof Δ (moved r d x y i) := by
  let A := moved (upAction r) (rise d) (rise x) (rise y) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · cases r <;> simp only [A,moved,linksAt,upAction,Action.form,Action.formulaMode,
        Action.term,Action.mode,Walk.left,Walk.value,Walk.ordinary,Walk.parameter,
        Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
        Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero]
      · exact initialMove .shift d x y
      · rename_i a
        exact initialMove (.inst a) d x y
    · cases r <;> simp only [A,moved,linksAt,upAction,Action.form,Action.formulaMode,
        Action.term,Action.mode,Walk.left,Walk.value,Walk.ordinary,Walk.parameter,
        atSuccessor,Formula.subst,Term.subst_unary,Term.subst_binary,
        Term.subst_ternary,stepRise,Term.subst,Fin.cases_zero]
      · exact advanceMove .shift (rise d) (rise x) (rise y) (.var 0)
      · rename_i a
        exact advanceMove (.inst (rise a)) (rise d) (rise x) (rise y) (.var 0)
  have e := Proof.allElim i h
  cases r <;> simp only [A,moved,linksAt,upAction,Action.form,Action.formulaMode,
    Action.term,Action.mode,Walk.left,Walk.value,Walk.ordinary,Walk.parameter,
    Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_ternary,dropRise,Term.subst,Fin.cases_zero] at e <;> exact e

def lift (x y i : Term n) :
    Proof Δ (.eq (raisedGoal (linksAt x y i))
      (linksAt (.binary Shift.expr x .zero) (.binary Shift.expr y .zero) i)) :=
  (act .shift .zero x y i).eqTrans (mapThree tableCode (.refl _)
    (Action.shiftTerm _ _).symmEq (Action.shiftTerm _ _).symmEq)

def instantiate (t x y i : Term n) :
    Proof Δ (.eq (instanceOf (linksAt x y i) t)
      (linksAt (.ternary Substitution.expr x .zero t)
        (.ternary Substitution.expr y .zero t) i)) :=
  (Action.instanceEq _ _).eqTrans ((act (.inst t) .zero x y i).eqTrans
    (mapThree tableCode (.refl _) (Action.substTerm _ _ _).symmEq
      (Action.substTerm _ _ _).symmEq))

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode