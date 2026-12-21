import TimeTravelZF.CertificateRouteFields

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}


def double (a : Term n) := raisedGoal (raisedGoal a)

def readThird (ctx : Proof Δ (envOk w (cons x (outerCtx (cons y (outerCtx (cons a g)))))))
    (ok : Proof Δ (well w (double a))) :
    Row Δ w (cons x (outerCtx (cons y (outerCtx (cons a g))))) (double a) := by
  have e := (mapOne Shift.liftContext (Template.extendShift (Δ := Δ) a g)).eqTrans
    (Template.extendShift _ _)
  have first := suffixNext (suffixZero (Δ := Δ)
    (cons x (outerCtx (cons y (outerCtx (cons a g))))))
  have second := suffixNext (first.eqTrans (Template.extendShift _ _))
  exact ⟨_,indexed ctx ok (second.eqTrans e)⟩

def raisedPair (a b : Term n) :
    Proof Δ (.eq (raisedGoal (Assembly.conj a b)) (Assembly.conj (raisedGoal a) (raisedGoal b))) :=
  Action.connective .shift 1 (by decide) (by decide) .zero a b

def doublePair (a b : Term n) :
    Proof Δ (.eq (double (Assembly.conj a b)) (Assembly.conj (double a) (double b))) :=
  (mapTwo Shift.form (raisedPair a b) (.refl .zero)).eqTrans (raisedPair _ _)

namespace Site
variable {B : Compiler.Layout} (S : Site B)

def selected : S.fact (double (selector B)) := by
  have v := atAddressOk B.trial S.argument (ClaimCode.safe _ body)
  have h := andOk S.keyOk v
  have ctx := S.inside.valid 0
  let r := readThird ctx (Lifting.weaken (Lifting.weaken h))
  exact Row.left ctx (Lifting.weaken (Lifting.weaken S.keyOk)) (r.cast (doublePair _ _))

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode