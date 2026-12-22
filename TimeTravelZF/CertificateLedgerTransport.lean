import TimeTravelZF.CertificateLedgerRecords

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 450000

open Template (HistoryRow Row pairMove)
open FamilyCode (presence inner)
open Walk (Action)
open Inaccessible.Induction (language)
open TreeScan.Travel (mem)


open Template.Standard (skip)
open Pattern (extend)
open PRA.Specialize
open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {g : Term 2}

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)




open AnswerCode.Route.Service (Site)

open AnswerCode.Route.Service.Site (Supply)


open AnswerCode.Route.Service (chargeLaw needed values body packedFrame ρ)
open AnswerCode.Route.Service.Site (Address)


open AnswerCode.Route.Service.Site



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
set_option maxHeartbeats 250000
set_option pp.maxSteps 310

def screenLogMove :
    let Q := responsePorts k P
    let w := selected k z P
    let D := chosen (Ξ := localInputs) k z P rest fallback cmd
    Proof localInputs (.eq (Supply.lift (z.ledgerSupply k Q))
      (JournalExtension.book (w.screenSlots k 0 10) D.guard Admission.Verify.Issue.Journal.answerTable)) := by
  intro Q w D
  let R := fullPorts k Q
  exact w.bookAcross k (w.frame k R.guarded) (w.guardedFrame k R)
    (Layout.slotsFor k w.input) (z.screenFrameOk k Q) (.var 10) D.valid
    (chosenGuard k z P rest fallback cmd)

def exitLogMove :
    let Q := responsePorts k P
    let w := selected k z P
    let R := fullPorts k Q
    let D := chosen (Ξ := localInputs) k z P rest fallback cmd
    let ν := (z.serviceSlot k Q).plug (w.exitSlots k) (w.trialArguments k R rest fallback cmd orig)
    Proof localInputs (.eq (Supply.lift (z.exitLedger k Q rest fallback cmd orig))
      (JournalExtension.book (ν 0 10) D.guard Admission.Verify.Issue.Journal.answerTable)) := by
  intro Q w R D ν
  exact w.bookAcross k (w.frame k R.guarded) (w.guardedFrame k R)
    (w.liftedSlots k) (z.exitFrameOk k Q rest fallback cmd orig)
    (w.exitLog k R rest fallback cmd orig) D.valid (chosenGuard k z P rest fallback cmd)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields