import TimeTravelZF.CertificateRecordClose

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
set_option maxHeartbeats 175000

def savedAccess {B : AnswerCode.Route.Compiler.Layout} (root : Site B)
    (pre mid xs : List (Supply B)) (a : Supply B) :
    (Supply.add root (pre ++ (mid ++ a :: xs))).fact (Supply.lift a) := by
  rw [← List.append_assoc]
  exact Supply.access root (pre ++ mid) xs a

def directSaved :=
  z.directCopySupply k (responsePorts k P) (z.responseRoom k P).copy

def directSavedRow
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P)))) :
    let Q := responsePorts k P
    let files := z.directFiles k P rest fallback cmd orig proofs (z.directSaved k P :: xs)
    (Supply.add (z.screenSite k Q) files).fact
      ((z.serviceSlot k Q).form ((selected k z P).screenSlots k) (Frozen.Transit.copied k)) := by
  intro Q files
  let root := z.screenSite k Q
  let S := Supply.add root files
  let w := selected k z P
  let R := fullPorts k Q
  let s := w.frame k R.guarded
  let pre := z.directPrefix k P rest fallback cmd orig proofs
  let row := savedAccess root pre [screenDenial k z P] xs (z.directSaved k P)
  let valid := z.screenFrameOk k Q
  have h := across s (w.guardedFrame k R) (Layout.slotsFor k w.input) valid (Frozen.Transit.copied k)
  exact Row.cast row h

def trialSaved :=
  z.trialCopySupply k (responsePorts k P) rest fallback cmd orig (z.responseRoom k P).copy

def trialSavedRow (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig))) :
    let Q := responsePorts k P
    let w := selected k z P
    let R := fullPorts k Q
    let files := z.certifiedFiles k P rest fallback cmd orig (z.trialSaved k P rest fallback cmd orig :: xs)
    (Supply.add (z.exitSite k Q rest fallback cmd orig) files).fact
      ((z.serviceSlot k Q).form (w.exitSlots k) (w.trialCopyFormula k R rest fallback cmd orig)) := by
  intro Q w R files
  let root := z.exitSite k Q rest fallback cmd orig
  let S := Supply.add root files
  let s := w.frame k R.guarded
  let pre := z.exitPrefix k P rest fallback cmd orig
  let mid := [z.certificateSupply k Q rest fallback cmd orig,exitDenial k z P rest fallback cmd orig]
  let row := savedAccess root pre mid xs (z.trialSaved k P rest fallback cmd orig)
  let valid := z.exitFrameOk k Q rest fallback cmd orig
  let h := across s (w.guardedFrame k R) (w.liftedSlots k) valid (w.trialCopyFormula k R rest fallback cmd orig)
  exact Row.cast row h


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields