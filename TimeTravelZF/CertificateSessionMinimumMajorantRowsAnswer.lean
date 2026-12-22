import TimeTravelZF.CertificateSessionMinimumMajorantRowsFinish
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

namespace LiftRows
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Replay.SetReply.Ticket.MobilePair
open Vault.Lower Path.Retain
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term



theorem splitBound {X Y : Aux.F → Formula n} (p : Der (fun A => .conj (X A) (Y A))) :
    Der X ∧ Der Y := by
  obtain ⟨r,hr⟩ := p
  have h : Below (fun A => Coding.node 2 (Coding.node (Arithmetic.Certificate.formula (X A))
    (Arithmetic.Certificate.formula (Y A)))) := (Below.rawHead (p := r) hr).second
  exact ⟨⟨fun A => (r A).conjLeft,Below.annotate (Γ := fun _ => []) (.constant _) h.second.first 3 hr⟩,
    ⟨fun A => (r A).conjRight,Below.annotate (Γ := fun _ => []) (.constant _) h.second.second 4 hr⟩⟩

theorem liftedSyntax : Lift.Syntax (fun A => A.substN (Aux.under Aux.nextVar)) := by
  obtain ⟨f,hf⟩ := majorize (Test.term (Arithmetic.Certificate.BinderCode.raiseN (.var (n := 1) 0)))
  refine ⟨f,fun A => ?_⟩
  change formulaCode (A.substN (Aux.under Aux.nextVar)) ≤ _
  rw [← Arithmetic.Certificate.BinderCode.raiseNEq (x := .var (n := 1) 0)
    (ρ := Fin.cases (formulaCode A) Fin.elim0) (C := A) rfl]
  exact hf _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem answer (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) {w : Aux.F → Frame n}
    (hw : Frame.Small w) :
    Der (fun A => guardOut G (w A) (val (form (Minimum.lowerBody A))) (val (form A))
      (Minimum.answer A (w A).y (w A).x (w A).c)) ∧
    Der (fun A => mobileOut k ρ (w A) (val (form (Minimum.lowerBody A)))
      (Minimum.answer A (w A).y (w A).x (w A).c)) := by
  have ha : Lift.Syntax id := ⟨.same,fun _ => Nat.le_refl _⟩
  have hs := liftedSyntax
  have low := pairBound (n := n) (u := fun _ => .lt (.var 0) (.var 1))
    (.constant _) hs
  have innerCost : Frame.Small (fun A => inner (w A)) :=
    ⟨binSmall _ (binSmall _ hw.y hw.v) (lhsSmall hw.x),binSmall _ hw.y (lhsSmall hw.x),
      rhsSmall (rhsSmall hw.x),rhsSmall (lhsSmall hw.c),hw.N,hw.p,hw.s,hw.log,hw.labels,hw.tape,hw.bound⟩
  have source := (readVal (n := n) (codePrice hs)).out.src
  have dest := (readVal (n := n) (codePrice ha)).out.src
  have tree := Lift.rebuildSmall ha innerCost.v innerCost.x innerCost.c
  have r := (rules G k ρ).derive id (fun _ => Aux.under Aux.nextVar) (fun A => inner (w A))
    ha hs innerCost.size
  have f := finishBound G k ρ hw low.src source dest tree
  exact splitBound (useLaw (useLaw f low.cert) r)

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
