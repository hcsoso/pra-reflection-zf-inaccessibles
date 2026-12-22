import TimeTravelZF.CertificateRelocateExitCompile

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

set_option maxHeartbeats 200000

set_option pp.maxSteps 350

def exitValid :
    Admissible localInputs ((selected k z P).exitSlots k)
      (layer (z.exitLayout k (responsePorts k P) rest fallback cmd orig)) :=
  twiceOk (z.exitFrameOk k (responsePorts k P) rest fallback cmd orig)

def exitEvidence (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig))) :
    let Q := responsePorts k P
    let w := selected k z P
    let R := fullPorts k Q
    let S := Supply.add (z.exitSite k Q rest fallback cmd orig) (z.certifiedFiles k P rest fallback cmd orig xs)
    S.fact ((z.serviceSlot k Q).form (w.exitSlots k) (w.certificateFormula k R rest fallback cmd orig)) := by
  intro Q w R S
  let root := z.exitSite k Q rest fallback cmd orig
  let pre := z.exitPrefix k P rest fallback cmd orig
  let row := Supply.access root pre (exitDenial k z P rest fallback cmd orig :: xs)
    (z.certificateSupply k Q rest fallback cmd orig)
  let s := w.frame k R.guarded
  let h := across s (w.guardedFrame k R) (w.liftedSlots k) (z.exitFrameOk k Q rest fallback cmd orig)
    (w.certificateFormula k R rest fallback cmd orig)
  exact Row.cast row h


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields