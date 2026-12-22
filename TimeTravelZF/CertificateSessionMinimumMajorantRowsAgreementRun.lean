import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementWalk
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan


namespace AgreementCost
open TreeScan.Library.Partial.Walk (entry run)
open TreeScan.Library.Partial


open Arithmetic.Certificate.Majorant.NegLift (Syntax Plan)


attribute [local irreducible] Arithmetic.Certificate.term
variable {p : Aux.F → Position n} {f : Aux.F → Aux.F} {src : Bool}
variable {w x : Aux.F → Term n}

theorem derive (leaves : Leaves src n) (hf : Syntax f) (hp : Below (fun A => cost (p A))) :
    AtStep src p (fun A => (p A).source src (f A)) (fun A => (p A).target src (f A)) := by
  have sub : Syntax (fun A => (f A).substN Signed.Term.var) := by
    simpa only [Aux.subN_id] using hf
  exact (walkRules leaves).derive f (fun _ => Signed.Term.var) p hf sub hp

theorem runDer (leaves : Leaves src n) (hf : Syntax f) (hw : Small w) (hx : Small x)
    (ha : Small (fun A => (Position.mk (w A) (x A) .zero .zero 0).source src (f A))) :
    let q A := Position.mk (w A) (x A) .zero .zero 0
    Equal (fun A => .binary (Library.Partial.Walk.run src) ((q A).source src (f A))
      ((q A).parameter src)) (fun A => (q A).target src (f A)) := by
  intro q
  have hz : Small (fun _ => Term.zero (n := n)) := .constant _
  have hq : Below (fun A => cost (q A)) :=
    hw.join (hx.join (hz.join (hz.join hz)))
  have hv := paramSmall src hq
  let r A := (q A).source src (f A)
  let p A := Position.mk (w A) (x A) (r A) (Rename.key (r A) ((q A).parameter src)) 0
  have hp : Below (fun A => cost (p A)) :=
    hw.join (hx.join (ha.join ((bin .pairCode ha hv).join hz)))
  have h := derive leaves hf hp
  exact ⟨bin _ ha hv,(pieces h).2,useLaw (beginRuleBound src ha (pieces h).2 hv) h⟩

theorem closeRun (leaves : Leaves true n) (hf : Syntax f) (hw : Small w) :
    Equal (fun A => Library.Partial.Walk.code (w A) (val (form (f A))))
      (fun A => Library.Partial.label (w A) 0 (f A)) :=
  runDer leaves hf hw (x := w) hw (readVal (codePrice hf)).out.src

theorem openRun (leaves : Leaves false n) (hf : Syntax f) (hw : Small w) (hx : Small x)
    (ha : Small (fun A => Library.Partial.label (w A) 1 (f A))) :
    Equal (fun A => Library.Partial.Walk.opened (Library.Partial.label (w A) 1 (f A)) (x A))
      (fun A => Library.Partial.label (Env.extended true (w A) (x A)) 0 (f A)) :=
  runDer leaves hf hw hx ha

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
