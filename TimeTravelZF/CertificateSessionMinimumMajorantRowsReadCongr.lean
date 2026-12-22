import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumPlan

import TimeTravelZF.CertificateSessionMinimumMajorantRowsCongruence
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

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)


open Script.Scan Lowering
open Rename


attribute [local irreducible] Arithmetic.Certificate.term
variable {a b : Aux.F → E n}


abbrev component (a b : Aux.F → E n) :=
  Equal (fun A => Partial.encode (a A)) (fun A => Partial.encode (b A))

theorem incCong {a b : Aux.F → E n} (e : component a b) :
    component (fun A => inc (a A)) (fun A => inc (b A)) :=
  (incCost a e.src).symm.trans ((unaryEqual incFn e).trans (incCost b e.dst))

theorem binCong {a b c d : Aux.F → E n} (m : Bool) (e : component a b) (q : component c d) :
    component (fun A => Partial.combine m (a A) (c A)) (fun A => Partial.combine m (b A) (d A)) :=
  (binCost m a c e.src q.src).symm.trans
    ((Equal.binary (binFn m) e q).trans (binCost m b d e.dst q.dst))

def reading (ν μ : Aux.F → Nat → E n) (t : Aux.Num) (A : Aux.F) :=
  Formula.eq (Partial.encode (Partial.read (ν A) t)) (Partial.encode (Partial.read (μ A) t))

theorem readCongrBound {ν μ : Aux.F → Nat → E n} {t : Aux.F → Aux.Num}
    (ht : NumLift.Size t)
    (same : ∀ r : Aux.F → Aux.F, NegLift.Syntax r → ∀ i : Aux.F → Nat, Below i →
      component (fun A => ν (r A) (i A)) (fun A => μ (r A) (i A))) :
    component (fun A => Partial.read (ν A) (t A)) (fun A => Partial.read (μ A) (t A)) := by
  let L (s : Aux.F → Aux.Num) (r : Aux.F → Aux.F) :=
    component (fun A => Partial.read (ν (r A)) (s A)) (fun A => Partial.read (μ (r A)) (s A))
  have rules : NumLift.Rules formulaCode (reading ν μ) := by
    constructor
    · intro i r hi hr
      exact (same r hr i hi).cert
    · intro r _
      exact (Equal.fixed (.refl (Partial.encode (E.lit (n := n) .zero)))).cert
    · intro s r _ _ e
      have j : L s r := eqOfDer e
      exact (incCong j).cert
    · intro s u r _ _ _ e q
      have j : L s r := eqOfDer e
      have k : L u r := eqOfDer q
      exact (binCong false j k).cert
    · intro s u r _ _ _ e q
      have j : L s r := eqOfDer e
      have k : L u r := eqOfDer q
      exact (binCong true j k).cert
  exact eqOfDer (rules.derive t id ht ⟨.same,fun _ => Nat.le_refl _⟩)

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
