import TimeTravelZF.CertificateInventoryTrial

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

def screenConsumer
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P)))) :=
  let Q := responsePorts k P
  let ys := xs
  let files := z.directFiles k P rest fallback cmd orig proofs ys
  let S := Supply.add (z.screenSite k Q) files
  let r := z.screenIssued k P rest fallback cmd orig proofs ys
  let w := selected k z P
  let R := channels k P
  z.completeScreen k P rest fallback cmd (B := z.screenLayout k Q) files S
    (z.serviceSlot k Q) (w.screenSlots k) (w.cycleFormula k R)
    (Dynamic.Cycle.fileAt (w.cost k R) (w.scanAt k R)) rfl r
    (z.screenResources k P rest fallback cmd orig proofs ys)
    (layerArgs k z P) (z.roomAt k P).2.2 (layerValid k z P) (screenHead k z P)
    (screenStart k z P)
    (screenAccess k z P rest fallback cmd (z.screenSite k Q)
      (z.directPrefix k P rest fallback cmd orig proofs) ys)
    ((w.input 4).subst ρ) (z.screenHeaderBound k P) (z.screenAmount k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields