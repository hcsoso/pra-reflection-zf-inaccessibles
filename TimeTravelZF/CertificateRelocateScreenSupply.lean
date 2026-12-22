import TimeTravelZF.CertificateRelocateTrialHead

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

theorem roomAt : Trip.cost k ≤ (z.serviceSlot k (responsePorts k P)).arity ∧
    3 < (z.serviceSlot k (responsePorts k P)).arity ∧
    formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k (responsePorts k P)).arity := z.deliveryBounds k (responsePorts k P) (Nat.le_of_lt (z.responseRoom k P).delivery)

def directPrefix
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig) :=
  let Q := responsePorts k P
  [z.screenSupply k Q rest fallback cmd orig proofs,z.sourceSupply k Q,
    z.directCycleSupply k Q (z.roomAt k P).2.2]

def directFiles
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P)))) :=
  z.directPrefix k P rest fallback cmd orig proofs ++ screenDenial k z P :: xs

def screenIssued
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P)))) :=
  let Q := responsePorts k P
  let cap := z.roomAt k P
  let r := z.directDelivery k Q rest fallback cmd orig cap.2.2 proofs
    (screenDenial k z P :: xs) cap.1
  r.issue (z.responseRoom k P).issue

def screenResources
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P)))) :
    let S := Supply.add (z.screenSite k (responsePorts k P)) (z.directFiles k P rest fallback cmd orig proofs xs)
    let r := z.screenIssued k P rest fallback cmd orig proofs xs
    let v := (selected k z P).screenSlots k
    Resources S k (Trip.patch r.arrival.paid
      ((z.serviceSlot k (responsePorts k P)).plug v Frozen.Transit.screenMap)) := by
  intro S r v
  exact r.resources (z.responseRoom k P).issue


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields