import TimeTravelZF.CertificateRouteArrival

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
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


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}



def locate (P : Plan) (safe : Safe P.claim) (ctx : Proof Δ (envOk (P.W e) (P.G e)))
    (arg : Proof Δ (expression (P.W e) (P.T e)))
    (start : Proof Δ (P.starts (catalogue x) (.numeral 10) e))
    (ok : Proof Δ (inForm w x)) (no : Proof Δ (P.signed.accepts (catalogue x) e).neg) :
    let j := P.signed.offset (catalogue x) e
    let u := P.signed.entryAt (catalogue x) e
    Proof Δ (.conj (occurrence x w j u)
      (P.service (rest u) (P.signed.failedIndex (catalogue x) e) e).neg) := by
  have f := P.isolate safe ctx arg start no
  have span := rootRange (P.signed.findFault no) (P.signed.locateFailure safe start no)
  exact .conjIntro (arrive (.conjIntro f.conjLeft f.conjRight.conjLeft) ok span)
    f.conjRight.conjRight

end Enumeration

namespace Concrete.Data
open Enumeration
open Bounds (inForm)
open Plan (flagAt addressMove negMove)
variable (D : Data) {Γ : List (Formula 2)}

def offsetOf := D.plan.signed.offset rows param
def body := rest (D.plan.signed.entryAt rows param)
def startAt := arrival (.var 1) (.var 0) D.offsetOf
def allowance := flagAt (endState (.var 1) (.var 0) D.offsetOf)
def keyIndex := plus (.numeral 10) (.unary .succ D.startAt)
def selectedAt :=
  atAddress D.trial D.argument
    (equals (.numeral keyCode) (.unary Target.numerals D.keyIndex))
def clauseAt :=
  Assembly.conj D.selectedAt (atAddress D.trial D.argument (.unary ClaimCode.generator D.body))

def checkedBranch :=
  (rules D.language).ok (.ternary D.branch D.body D.keyIndex param)
    D.w D.context (Assembly.neg D.clauseAt)

def verified (offset : Proof Γ (.eq D.offsetOf (.unary .succ D.startAt)))
    (h : Proof Γ D.checkedBranch) :
    Proof Γ (D.plan.service D.body (D.plan.signed.failedIndex rows param) param) := by
  have i := mapTwo .add (.refl (.numeral 10)) offset.symmEq
  have key := pairMove 1 (.refl (.numeral keyCode)) (mapOne Target.numerals i)
  have sel := (D.addressEq _).eqTrans (addressMove D.trial (D.plan.T param) key)
  have form := negMove (pairMove 2 sel (D.addressEq (.unary ClaimCode.generator D.body)))
  have code := mapThree D.branch (.refl D.body) i.symmEq (.refl param)
  exact (mapOne (course (Scan.step (rules D.language).scanner)) code).eqTrans
    (h.eqTrans (mapTwo .nodeCode D.bound.symmEq
      (mapTwo .nodeCode (read D.context).symmEq form)))

/-- Only a subtable occurring in this particular source may be requested.
The width includes every existential binder traversed on the path. -/
def Service (Γ : List (Formula 2)) :=
  Proof (D.accepted.neg :: Γ) (Enumeration.position rows D.startAt D.body) →
  Proof (D.accepted.neg :: Γ) (inForm D.allowance D.body) →
  Proof (D.accepted.neg :: Γ) D.checkedBranch

def admit (ctx : Proof Γ (envOk D.w D.context)) (arg : Proof Γ (expression D.w D.argument))
    (ok : Proof Γ (Uniform.admissible (.var 0) (.var 1))) (service : D.Service Γ) :
    Proof Γ D.accepted := by
  refine TreeScan.Orient.split D.accepted (.logical (.premise .zero)) ?_
  have q := locate D.plan ClaimCode.safe (PRA.under D.accepted.neg (D.contextOk ctx))
    (PRA.under _ (D.termOk arg)) D.begins (PRA.under _ (Bounds.initial ok))
    (.logical (.premise .zero))
  have h := service q.conjLeft.conjRight.conjLeft q.conjLeft.conjRight.conjRight
  exact .absurd (q.conjRight.impElim (D.verified q.conjLeft.conjLeft h))

end Concrete.Data
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode