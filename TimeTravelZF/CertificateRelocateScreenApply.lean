import TimeTravelZF.CertificateRelocateTrialLemma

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

set_option maxHeartbeats 180000
set_option pp.maxSteps 300

def issuePremise {B : AnswerCode.Route.Compiler.Layout} (files : List (Supply B))
    (site : Site (Supply.expand B files)) (s : Slot 2) (v : Pattern.Slots 2 29)
    (A J : Formula 29) (eq : A = Dynamic.Cycle.finish k J)
    (r : Trip.Issued site s k v A)
    (res : Resources site k (Trip.patch r.arrival.paid (s.plug v Frozen.Transit.screenMap)))
    (plan : Admission.Verify.Issue.Journal.Return.Spec localInputs k)
    (q : Fin 4 → Term 2)
    (bound : formulaPeak (Dynamic.Cycle.law k) < s.arity)
    (valid : ∀ i, Proof localInputs (expression (layer B) (q i)))
    (hdr : Template.Bundle.Destination.headerOk localInputs k q (v 0))
    (start : Proof localInputs (.eq (v 0 28) (q 0)))
    (no : site.fact (plan.denial.atArgs q)) :
    let slots := Trip.patch r.arrival.paid (s.plug v Frozen.Transit.screenMap)
    let u := arrived k slots (padded v 17) (padded v 18) (q 1)
    HistoryRow (language k) localInputs (layer B) (site.inside.tail 0) (plan.premiseAt q u) := by
  subst A
  exact assembleDirect k (S := site) (J := J) (v := v) (q := q) plan
    r.arrival.paid res r.valid bound r.records valid hdr start no

def compileScreen
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P))))
    (site : Site (Supply.expand (z.screenLayout k (responsePorts k P))
      (z.directFiles k P rest fallback cmd orig proofs xs)))
    (r : Trip.Issued site (z.serviceSlot k (responsePorts k P)) k ((selected k z P).screenSlots k)
      ((selected k z P).cycleFormula k (channels k P)))
    (res : Resources site k (Trip.patch r.arrival.paid
      ((z.serviceSlot k (responsePorts k P)).plug ((selected k z P).screenSlots k) Frozen.Transit.screenMap)))
    (no : site.fact ((chosen (Ξ := localInputs) k z P rest fallback cmd).denial.atArgs (layerArgs k z P))) :=
  issuePremise k (z.directFiles k P rest fallback cmd orig proofs xs) site
    (z.serviceSlot k (responsePorts k P)) ((selected k z P).screenSlots k)
    ((selected k z P).cycleFormula k (channels k P))
    (Dynamic.Cycle.fileAt ((selected k z P).cost k (channels k P))
      ((selected k z P).scanAt k (channels k P))) rfl r res
    (chosen k z P rest fallback cmd) (layerArgs k z P) (z.roomAt k P).2.2
    (layerValid k z P) (screenHead k z P) (screenStart k z P) no


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields