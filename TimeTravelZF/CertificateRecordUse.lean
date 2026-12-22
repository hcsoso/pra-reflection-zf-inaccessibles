import TimeTravelZF.CertificateRecordActivate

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
set_option maxHeartbeats 180000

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

set_option pp.maxSteps 320
set_option maxHeartbeats 140000

def screenFromRow (room : ResponseRoom k (z.serviceSlot k P))
    (files : List (Supply (z.screenLayout k P)))
    (row : (Supply.add (z.screenSite k P) files).fact
      ((z.serviceSlot k P).form ((z.catalogFields k P).screenSlots k) (Frozen.Transit.copied k))) :=
  let w := z.catalogFields k P
  let R := fullPorts k P
  savedDirectAt k (Supply.add (z.screenSite k P) files) (w.frame k R.guarded)
    (w.guardedFrame k R) (Layout.slotsFor k w.input) (z.screenFrameOk k P) rfl room row

def trialFromRow (room : ResponseRoom k (z.serviceSlot k P))
    (files : List (Supply (z.exitLayout k P rest fallback cmd orig)))
    (row : (Supply.add (z.exitSite k P rest fallback cmd orig) files).fact
      ((z.serviceSlot k P).form ((z.catalogFields k P).exitSlots k)
        ((z.catalogFields k P).trialCopyFormula k (fullPorts k P) rest fallback cmd orig))) :=
  let w := z.catalogFields k P
  let R := fullPorts k P
  savedTrialAt k (Supply.add (z.exitSite k P rest fallback cmd orig) files) (w.frame k R.guarded)
    (w.guardedFrame k R) (w.liftedSlots k) (z.exitFrameOk k P rest fallback cmd orig)
    (w.exitAddress k R rest fallback cmd orig) rfl room
    (w.trialArguments k R rest fallback cmd orig) (w.trialReceiver k R rest fallback cmd orig)
    (w.trialCopyFormula k R rest fallback cmd orig) (w.copyShape k R rest fallback cmd orig) row


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields