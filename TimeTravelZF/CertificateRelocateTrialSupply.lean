import TimeTravelZF.CertificateRelocateScreenCase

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

set_option maxHeartbeats 300000
set_option pp.maxSteps 380

def exitPrefix :=
  let Q := responsePorts k P
  let cap := z.roomAt k P
  z.trialFiles k Q rest fallback cmd orig cap.2.1
    [z.trialCycleSupply k Q rest fallback cmd orig cap.2.2]

def certifiedFiles (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig))) :=
  let Q := responsePorts k P
  z.exitPrefix k P rest fallback cmd orig ++
    z.certificateSupply k Q rest fallback cmd orig :: exitDenial k z P rest fallback cmd orig :: xs

def exitIssued (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig))) :=
  let Q := responsePorts k P
  let cap := z.roomAt k P
  let r := z.trialDelivery k Q rest fallback cmd orig cap.2.2 cap.2.1
    (z.certificateSupply k Q rest fallback cmd orig :: exitDenial k z P rest fallback cmd orig :: xs) cap.1
  r.issue (z.responseRoom k P).issue

def exitResources (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig))) :
    let Q := responsePorts k P
    let S := Supply.add (z.exitSite k Q rest fallback cmd orig) (z.certifiedFiles k P rest fallback cmd orig xs)
    let r := z.exitIssued k P rest fallback cmd orig xs
    let w := selected k z P
    Resources S k (Trip.patch r.arrival.paid ((z.serviceSlot k Q).plug (w.exitSlots k)
      (w.exitMap k (fullPorts k Q) rest fallback cmd orig))) := by
  intro Q S r w
  exact r.resources (z.responseRoom k P).issue


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields