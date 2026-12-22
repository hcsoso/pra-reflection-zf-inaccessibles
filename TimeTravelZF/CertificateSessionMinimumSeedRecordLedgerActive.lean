import TimeTravelZF.CertificateSessionMinimumSeedRecordLedgerRows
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open AnswerCode.Route.Service.Site
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

include h in
private def recordUse (files : List (Supply (z.recordLayout k P rest fallback T a σ v)))
    (S : Site (Supply.expand (z.recordLayout k P rest fallback T a σ v) files))
    (row : S.fact ((z.serviceSlot k (firstPorts k P T)).form
      (recordSlots σ) (z.recordCopyFormula k P rest fallback T a))) :
    S.Active k ((z.serviceSlot k (firstPorts k P T)).plug (recordSlots σ) (z.recordArguments k P rest fallback T a)) := by
  let M := modePorts k (launchPorts k P T.scan)
  let Q := firstPorts k P T
  let w := selected k z M
  let R := fullPorts k Q
  have eq : (z.recordLayout k P rest fallback T a σ v).argument =
      (z.seedFrame k P T).expr (extend σ 0) seedAddress := rfl
  exact savedTrialAt k S (z.seedFrame k P T)
    (w.guardedFrame k R) (extend σ) (z.recordFrameOk k P rest fallback T a σ v h)
    seedAddress eq (z.responseRoom k M)
    (z.recordArguments k P rest fallback T a) (z.recordReceiver k P rest fallback T a)
    (z.recordCopyFormula k P rest fallback T a) (z.recordCopyShape k P rest fallback T a) row

def recordActive (xs : List (Supply (z.recordLayout k P rest fallback T a σ v))) :=
  let files := z.recordFiles k P rest fallback T a σ v books (z.recordCopy k P rest fallback T a σ v :: xs)
  let S := Supply.add (z.recordSite k P rest fallback T a σ v) files
  z.recordUse k P rest fallback T a σ v h files S (z.recordSavedRow k P rest fallback T a σ v books h xs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
