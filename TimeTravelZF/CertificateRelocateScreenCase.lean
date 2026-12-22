import TimeTravelZF.CertificateRelocateScreenSupply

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

def assembleDirect {B : AnswerCode.Route.Compiler.Layout} {S : Site B}
    {s : Slot 2} {v : Pattern.Slots 2 29} {J : Formula 29}
    {q : Fin 4 → Term 2}
    (plan : Admission.Verify.Issue.Journal.Return.Spec localInputs k)
    (paid : S.Paid s)
    (res : Resources S k (Trip.patch paid (s.plug v Frozen.Transit.screenMap)))
    (ok : Admissible localInputs v (layer B))
    (bound : formulaPeak (Dynamic.Cycle.law k) < s.arity)
    (row : S.fact (s.form v (Dynamic.Cycle.finish k J)))
    (valid : ∀ i, Proof localInputs (expression (layer B) (q i)))
    (hdr : Template.Bundle.Destination.headerOk localInputs k q (v 0))
    (start : Proof localInputs (.eq (v 0 28) (q 0)))
    (no : S.fact (plan.denial.atArgs q)) :
    let slots := Trip.patch paid (s.plug v Frozen.Transit.screenMap)
    let u := arrived k slots (padded v 17) (padded v 18) (q 1)
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0) (plan.premiseAt q u) := by
  intro slots u
  let sync := directSync (τ₀ := v) paid
  let phys := res.fromCycle paid.address.good bound ok sync (valid 1) (J := J) row
  exact screenPremises paid plan (paddedOk ok 17) (paddedOk ok 18) valid hdr start
    (Row.history no (language k)) res phys


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields