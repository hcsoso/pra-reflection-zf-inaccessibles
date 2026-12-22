import TimeTravelZF.CertificateInventoryScreen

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

def concludeTrial {B : AnswerCode.Route.Compiler.Layout} {S : Site B}
    {s : Slot 2} {v : Pattern.Slots 2 m} {q : Fin 4 → Term 2} {input : Term 2}
    (D : Dynamic.Session) (index : D.k = k)
    (p a table t : Term m) (paid : S.Paid s)
    (ok : Admissible localInputs v (layer B))
    (headroom : headerWidth k ≤ s.arity)
    (valid : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (amount : Proof localInputs (.eq (s.expr (v 0) p) (q 1)))
    (price : Proof localInputs (.eq (s.expr (v 0) (.unary D.fuel p)) (q 2)))
    (tab : Proof localInputs (.eq (s.expr (v 0) table) (q 3))) :
    let slots := Trip.patch paid (s.plug v (D.transitMap p a table t))
    let ν := s.plug v (D.cycleMap p a table t)
    let plan := chosen (Ξ := localInputs) k z P rest fallback cmd
    S.Active k ν →
    Resources S k slots →
    HeaderBound localInputs k (layer B) (ν 0 21) input →
    Records S (language k) plan ν →
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0)
      (plan.premiseAt q (arrived k slots (padded ν 17) (padded ν 18) (q 1))) →
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0) bottom := by
  subst k
  intro slots ν plan active res budget data prem
  let cap := z.chosenCapacity D.k P rest fallback cmd
  let sync := sameTrial D paid v p a table t
  have eq : ν 0 21 = slots 0 0 := sync 0 (by decide)
  rw [eq] at budget
  let hdr := transitHeader (τ := v) (q := q) (l₀ := padded ν 17) (t₀ := padded ν 18)
    D paid headroom p a table t amount price tab
  exact res.conclude (selected D.k z P) P rest fallback cmd active sync budget
    (s.plugOk paid.address.good ok _) amount valid hdr cap.1 cap.2.1 cap.2.2 data prem

def trialBudget :
    let Q := responsePorts k P
    let w := selected k z P
    let R := fullPorts k Q
    let ν := (z.serviceSlot k Q).plug (w.exitSlots k) (w.trialArguments k R rest fallback cmd orig)
    HeaderBound localInputs k (layer (z.exitLayout k Q rest fallback cmd orig)) (ν 0 21)
      (Pattern.replace ρ (w.liftedSlots k) 2 21) := by
  intro Q w R ν
  exact z.trialBound k Q rest fallback cmd orig (Pattern.replace ρ (w.liftedSlots k) 2)
    ((z.exitFrameOk k Q rest fallback cmd orig).valid 2 21) (z.responseRoom k P).journal.space.header


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields