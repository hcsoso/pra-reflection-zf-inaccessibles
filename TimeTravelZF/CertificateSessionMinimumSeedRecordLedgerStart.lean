import TimeTravelZF.CertificateSessionMinimumSeedRecordLedger
import TimeTravelZF.CertificateSessionMinimumSeedAccess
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
open Template (Row pairMove)
open TreeScan.Travel (mem)
open Walk (Action)
variable (books : z.recordBegin k P rest fallback T a σ)

include books

def recordBalance : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let R := fullPorts k (firstPorts k P T)
  let w := z.catalogFields k (firstPorts k P T)
  let G := z.answerScope k P rest fallback T a σ v
  let S := z.seedFrame k P T
  let log := z.seedLog k P rest fallback T a
  let q := w.ordinaryAtFrame k R.guarded
  have ok := w.guardedFrame k R
  have h := S.formulaOk ok v.up (solvent q log)
  have ret := z.seedLogReturn k P rest fallback T a σ v
  have rule := (Dynamic.Session.restoreBalance (slot := S) (Δ := []) q (rise a.base) log).run ok v.up G
  exact ⟨_,h,HistoryRow.apply (HistoryRow.apply (Row.history rule _) (ret.history _)) books.2⟩

def recordArchive : Supply (z.recordLayout k P rest fallback T a σ v) := by
  let R := fullPorts k (firstPorts k P T)
  let w := z.catalogFields k (firstPorts k P T)
  let G := z.answerScope k P rest fallback T a σ v
  let S := z.seedFrame k P T
  let log := z.seedLog k P rest fallback T a
  let q := w.ordinaryAtFrame k R.guarded
  have ok := w.guardedFrame k R
  have ret := z.seedLogReturn k P rest fallback T a σ v
  have new := S.formulaOk ok v.up.up (mem (rise log) (.var 0))
  have miss := S.formulaOk ok v.up.up (prior q (.var 0)).neg
  have ans := answerClosed (.unary .succ width)
  have rule := Template.moveArchive G
    (S.formulaOk ok v.up.up (mem (rise (rise a.base)) (.var 0))) new miss ans
  exact ⟨_,allOk (arrowOk new (arrowOk miss ans)),
    HistoryRow.apply (HistoryRow.apply (rule.history _) books.1) (ret.history _)⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
