import TimeTravelZF.CertificateSessionMinimumSeedRead
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)




open AnswerCode.Route.Service (Site ρ relocate)
open AnswerCode.Route.Service.Site (Supply)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)
open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
variable (v : Admissible hypotheses σ width)


open TreeScan.Travel (mem)
open Template (Row pairMove)

variable (h : z.recordBegin k P rest fallback T a σ)

def seedAnswerLookup (h : z.recordBegin k P rest fallback T a σ) :
    HistoryRow (language k) hypotheses (.unary .succ width)
      ((z.answerScope k P rest fallback T a σ v).tail 0)
      (AnswerCode.Route.atAddress true (z.recordLayout k P rest fallback T a σ v).argument
        (.unary (AnswerCode.answers ClaimCode.generator) (.var 1))) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let R := fullPorts k Q
  let S := z.seedFrame k P T
  let G := z.answerScope k P rest fallback T a σ v
  let q := w.ordinaryAtFrame k R.guarded
  have l := SeedBook.lookup k q (rise a.base) seedAddress (S := S)
    (w.guardedFrame k R) v.up G h.1
  have r := z.seedAccess k P rest fallback T a σ v
  have out := HistoryRow.apply (HistoryRow.apply l (r.1.history _)) (r.2.history _)
  have e := Inert.fixedForm .shift (answerClosed .zero)
  exact out.cast (mapTwo Substitution.instantiate e.symmEq (.refl _))

include v in
def seedCredit (h : z.recordBegin k P rest fallback T a σ) :
    z.answerRow k P rest fallback T a σ
      ((z.seedFrame k P T).form (extend σ) (numberCost seedAddress)) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let R := fullPorts k Q
  let S := z.seedFrame k P T
  let G := z.answerScope k P rest fallback T a σ v
  let q := w.ordinaryAtFrame k R.guarded
  have rule := (SeedBook.payment q (rise a.base) seedAddress (S := S)).run
    (w.guardedFrame k R) v.up G
  have l := HistoryRow.apply (Row.history rule (language k)) h.2
  have r := z.seedAccess k P rest fallback T a σ v
  exact HistoryRow.apply (HistoryRow.apply l (r.1.history _)) (r.2.history _)

def recordPayment (h : z.recordBegin k P rest fallback T a σ) :
    Supply (z.recordLayout k P rest fallback T a σ v) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let S := z.seedFrame k P T
  have ok := S.formulaOk (w.guardedFrame k (fullPorts k Q)) v.up (numberCost seedAddress)
  exact ⟨_,ok,z.seedCredit k P rest fallback T a σ v h⟩

theorem recordPaidFormula (h : z.recordBegin k P rest fallback T a σ) :
    (z.recordPayment k P rest fallback T a σ v h).formula =
      (z.seedFrame k P T).form (extend σ) (numberCost seedAddress) := rfl

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
