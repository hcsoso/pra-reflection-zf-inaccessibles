import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementQuote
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

open Source.Quote (num mk)

abbrev Work (src : Bool) (p : Aux.F → Position n) (f : Aux.F → Aux.F) :=
  AtStep src p (fun A => (p A).source src (f A)) (fun A => (p A).target src (f A))

theorem onAtoms (r : ∀ (a : Aux.F → Aux.Num) (i : Aux.F → Nat) (p : Aux.F → Position n),
      Syntax (fun A => .row (a A) (i A)) → Below (fun A => cost (p A)) →
      Work src p (fun A => .row (a A) (i A)))
    (e : ∀ (a b : Aux.F → Aux.Num) (p : Aux.F → Position n),
      Syntax (fun A => .numEq (a A) (b A)) → Below (fun A => cost (p A)) →
      Work src p (fun A => .numEq (a A) (b A)))
    (l : ∀ (a b : Aux.F → Aux.Num) (p : Aux.F → Position n),
      Syntax (fun A => .lt (a A) (b A)) → Below (fun A => cost (p A)) →
      Work src p (fun A => .lt (a A) (b A))) :
    Leaves src n := by
  intro j hj u p he hu hp
  by_cases h : j < 5
  · exact staticStep h he hu hp
  have cases : j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl
  · have s (A : Aux.F) : ∃ z : Aux.Num × Nat, u A = .row z.1 z.2 := by
      have q := he A
      revert q
      cases u A <;> intro q <;> simp only [NegLift.tag] at q <;> first | contradiction | exact ⟨(_, _),rfl⟩
    let a A := (Classical.choose (s A)).1
    let b A := (Classical.choose (s A)).2
    have eq : u = fun A => .row (a A) (b A) := funext (fun A => Classical.choose_spec (s A))
    rw [eq] at hu ⊢
    exact r a b p hu hp
  · have s (A : Aux.F) : ∃ z : Aux.Num × Aux.Num, u A = .numEq z.1 z.2 := by
      have q := he A
      revert q
      cases u A <;> intro q <;> simp only [NegLift.tag] at q <;> first | contradiction | exact ⟨(_, _),rfl⟩
    let a A := (Classical.choose (s A)).1
    let b A := (Classical.choose (s A)).2
    have eq : u = fun A => .numEq (a A) (b A) := funext (fun A => Classical.choose_spec (s A))
    rw [eq] at hu ⊢
    exact e a b p hu hp
  · have s (A : Aux.F) : ∃ z : Aux.Num × Aux.Num, u A = .lt z.1 z.2 := by
      have q := he A
      revert q
      cases u A <;> intro q <;> simp only [NegLift.tag] at q <;> first | contradiction | exact ⟨(_, _),rfl⟩
    let a A := (Classical.choose (s A)).1
    let b A := (Classical.choose (s A)).2
    have eq : u = fun A => .lt (a A) (b A) := funext (fun A => Classical.choose_spec (s A))
    rw [eq] at hu ⊢
    exact l a b p hu hp

theorem closeLeaves : Leaves true n := by
  refine onAtoms (fun _ _ _ => closeRow) ?_ ?_
  · intro a b p h hp
    exact closePair (a := fun A => num (a A)) (b := fun A => num (b A))
      (j := 6) (.inl rfl) (codePrice h) hp
  · intro a b p h hp
    exact closePair (a := fun A => num (a A)) (b := fun A => num (b A))
      (j := 7) (.inr rfl) (codePrice h) hp

theorem codeEq (hf : Syntax f) (hw : Small w) :
    Equal (fun A => Library.Partial.Walk.code (w A) (val (form (f A))))
      (fun A => Library.Partial.label (w A) 0 (f A)) :=
  closeRun closeLeaves hf hw

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
