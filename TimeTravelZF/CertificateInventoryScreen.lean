import TimeTravelZF.CertificateInventoryDirect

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

def completeScreen {B : AnswerCode.Route.Compiler.Layout} (files : List (Supply B))
    (site : Site (Supply.expand B files)) (s : Slot 2) (v : Pattern.Slots 2 29)
    (A J : Formula 29) (eq : A = Dynamic.Cycle.finish k J)
    (r : Trip.Issued site s k v A)
    (res : Resources site k (Trip.patch r.arrival.paid (s.plug v Frozen.Transit.screenMap)))
    (q : Fin 4 → Term 2)
    (bound : formulaPeak (Dynamic.Cycle.law k) < s.arity)
    (valid : ∀ i, Proof localInputs (expression (layer B) (q i)))
    (hdr : headerOk localInputs k q (v 0))
    (start : Proof localInputs (.eq (v 0 28) (q 0)))
    (no : site.fact ((chosen (Ξ := localInputs) k z P rest fallback cmd).denial.atArgs q))
    (input : Term 2)
    (budget : HeaderBound localInputs k (layer B) (v 0 21) input)
    (price : Proof localInputs (.eq (v 0 20) (q 1)))
    (active : site.Active k v)
    (records : Records site (language k) (chosen k z P rest fallback cmd) v) :
    HistoryRow (language k) localInputs (layer B) (site.inside.tail 0) bottom := by
  let prem := issuePremise k files site s v A J eq r res (chosen k z P rest fallback cmd)
    q bound valid hdr start no
  exact z.concludeScreen k P rest fallback cmd (S := site) (v := v)
    (q := q) (s := s) (input := input) r.arrival.paid active res r.valid budget
    valid price hdr records prem


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields