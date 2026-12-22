import TimeTravelZF.CertificateSessionMinimumMajorantRowsCombine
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

theorem priceAt {f : Aux.F → Program 2} (h : Generates f) : Priced f := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := majorize (Test.term t)
  refine ⟨u,fun A => ?_⟩
  change Arithmetic.Certificate.program (f A) ≤ _
  rw [← ht]
  exact hu _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem codePrice {u : Aux.F → Aux.F} (hu : Below (fun A => formulaCode (u A))) :
    Priced (fun A => form (u A)) := by
  obtain ⟨f,hf⟩ := priceAt (f := form) (Generates.quoted (x := .var 0) (fun _ => rfl))
  exact (hu.apply f).congr (fun A => hf (u A))

theorem readVal {u : Aux.F → Program 2} (hu : Priced u) :
    Reads (TreeScan.Library.Encode.args (n := n)) u (fun A => val (u A)) :=
  ⟨hu,Equal.refl (Below.app (xs := fun _ => TreeScan.Library.Encode.args) hu (fun _ => .constant _))⟩

theorem readTag (i : Nat) {u : Aux.F → Program 2} {x : Aux.F → Term n}
    (h : Reads TreeScan.Library.Encode.args u x) :
    Reads TreeScan.Library.Encode.args (fun A => Lowering.fixed i (u A)) (fun A => tagTerm i (x A)) :=
  Reads.binary .nodeCode (.fixed (numeralEquation _ i)) h

theorem pairBound {u v : Aux.F → Aux.F} (hu : Below (fun A => formulaCode (u A)))
    (hv : Below (fun A => formulaCode (v A))) :
    Equal (fun A => val (n := n) (form (.conj (u A) (v A))))
      (fun A => joinCode 9 (val (form (u A))) (val (form (v A)))) :=
  (readTag 9 (Reads.binary .pairCode (readVal (n := n) (codePrice hu))
    (readVal (codePrice hv)))).out

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
