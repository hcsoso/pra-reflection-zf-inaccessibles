import TimeTravelZF.CertificateInventoryScreenResult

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

def completeTrial {B : AnswerCode.Route.Compiler.Layout} (files : List (Supply B))
    {S : Site (Supply.expand B files)}
    {s : Slot 2} {v : Pattern.Slots 2 30} {q : Fin 4 → Term 2}
    (D : Dynamic.Session) (index : D.k = k)
    (paid : S.Paid s) (ok : Admissible localInputs v (layer B))
    (gt : 3 < s.arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < s.arity)
    (headroom : headerWidth k ≤ s.arity)
    (bound : formulaPeak (Dynamic.Cycle.law k) < s.arity)
    (A : Formula 30) (F : Fin 26 → Term 30)
    (eq : A = Slot.resultAt D (.var 20) (.var 17) baseState.log (requestData orig)
      (.var 27) (requestState orig) baseState.current)
    (mapEq : F = Slot.trialMap D (.var 20) (.var 17) baseState.log (requestData orig)
      (.var 27) (requestState orig) baseState.current)
    (cert : S.fact (s.form v A))
    (valid : ∀ i, Proof localInputs (expression (layer B) (q i)))
    (start : Proof localInputs (.eq (v 0 29) (q 0)))
    (input : Proof localInputs (.eq (v 0 21) (q 1)))
    (fuel : Program 1) (fuelEq : fuel = D.fuel)
    (price : Proof localInputs (.eq (s.expr (v 0) (.unary fuel (.var 21))) (q 2)))
    (tab : Proof localInputs (.eq (v 0 28) (q 3)))
    (no : S.fact ((chosen (Ξ := localInputs) k z P rest fallback cmd).denial.atArgs q))
    (origin : Term 2) (G : Fin 29 → Term 30) :
    let x := rise (Restart.payload (.var 20) baseState.current (.var 17)
      (TreeScan.Travel.pair baseState.log (requestData orig)))
    let last := D.loop x (rise (requestState orig)) (.var 0)
    let slots := Trip.patch paid (s.plug v F)
    G = D.cycleMap (.var 21) x (.var 28) last →
    Resources S k slots →
    HeaderBound localInputs k (layer B) (s.plug v G 0 21) origin →
    S.Active k (s.plug v G) →
    Records S (language k) (chosen k z P rest fallback cmd) (s.plug v G) →
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0) bottom := by
  intro x last slots eqG res budget active records
  let prem := issuedTrialFixed k orig files (S := S) (s := s) (v := v) (q := q)
    D index (chosen k z P rest fallback cmd) paid ok gt room headroom bound
    A F eq mapEq cert valid start input fuel fuelEq price tab no res
  subst F
  subst G
  subst fuel
  exact z.concludeTrial k P rest fallback cmd (S := S) (s := s) (v := v) (q := q)
    (input := origin) D index (.var 21) x (.var 28) last paid ok headroom valid
    input price tab active res budget records prem


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields