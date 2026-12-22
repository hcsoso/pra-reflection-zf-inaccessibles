import TimeTravelZF.CertificateInventoryCapacity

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

def concludeScreen {B : AnswerCode.Route.Compiler.Layout} {S : Site B}
    {s : Slot 2} {v : Pattern.Slots 2 29} {q : Fin 4 → Term 2} {input : Term 2}
    (paid : S.Paid s) (active : S.Active k v)
    (res : Resources S k (Trip.patch paid (s.plug v Frozen.Transit.screenMap)))
    (ok : Admissible localInputs v (layer B))
    (budget : HeaderBound localInputs k (layer B) (v 0 21) input)
    (valid : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (price : Proof localInputs (.eq (v 0 20) (q 1)))
    (hdr : headerOk localInputs k q (v 0)) :
    let slots := Trip.patch paid (s.plug v Frozen.Transit.screenMap)
    let plan := chosen (Ξ := localInputs) k z P rest fallback cmd
    Records S (language k) plan v →
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0)
      (plan.premiseAt q (arrived k slots (padded v 17) (padded v 18) (q 1))) →
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0) bottom := by
  intro slots plan data prem
  let cap := z.chosenCapacity k P rest fallback cmd
  exact res.conclude (selected k z P) P rest fallback cmd active (sameDirect paid) budget ok
    price valid (Trip.Issued.screenHeader (τ₀ := v) paid hdr) cap.1 cap.2.1 cap.2.2 data prem

def screenHeaderBound :
    let w := selected k z P
    HeaderBound localInputs k (layer (z.screenLayout k (responsePorts k P)))
      (w.screenSlots k 0 21) ((w.input 4).subst ρ) :=
  HeaderBound.direct k (selected k z P).input 2 ((z.screenFrameOk k (responsePorts k P)).valid 2 20)

def screenAmount :
    Proof localInputs (.eq ((selected k z P).screenSlots k 0 20) (layerArgs k z P 1)) :=
  layerAt k z P 1


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields