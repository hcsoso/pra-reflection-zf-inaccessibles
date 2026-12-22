import TimeTravelZF.CertificateSessionMinimumMajorantRowsLeaf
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



open Arithmetic.Certificate (program args)

theorem peel (A : Aux.F) : ∃ p, form A = Lowering.fixed (Lift.tag A) p := by
  cases A <;> exact ⟨_,rfl⟩

theorem tagRead {j : Nat} {u : Aux.F → Aux.F} (h : Lift.Syntax u)
    (eq : ∀ A, Lift.tag (u A) = j) :
    ∃ p : Aux.F → Term n, Small p ∧ Equal (fun A => val (form (u A))) (fun A => tagTerm j (p A)) := by
  let f A := Classical.choose (peel (u A))
  have e (A : Aux.F) : form (u A) = Lowering.fixed j (f A) := by
    rw [← eq A]
    exact Classical.choose_spec (peel (u A))
  have c := codePrice h
  have hf : Priced f := c.congr (fun A => by
    dsimp only
    rw [e]
    exact Nat.le_trans (Nat.le_of_lt left) (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right)
      (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right) (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right) (Nat.le_of_lt Arithmetic.Certificate.Majorant.right)))))
  have r := readVal (n := n) hf
  refine ⟨_,r.out.dst,?_⟩
  simp only [e]
  exact (readTag j r).out

theorem sameTag (a : Aux.F) (σ : Nat → Aux.Num) : Lift.tag (a.substN σ) = Lift.tag a := by
  cases a <;> rfl

theorem atomRebuild (a : Aux.F) (h : Lift.tag a < 9) (w : Frame n) :
    NumericLift.rebuild a w.v w.x w.c = build w (val (form a)) .zero .zero := by
  cases a <;> first | rfl | simp [Lift.tag] at h

theorem memberFixed (a : Aux.F) (σ : Nat → Aux.Num) (h : Lift.tag a = 1) : a.substN σ = a := by
  cases a <;> first | rfl | simp [Lift.tag] at h

theorem atomRule (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (j : Nat) (hj : j < 9)
    (u : Aux.F → Aux.F) (σ : Aux.F → Nat → Aux.Num) (v : Aux.F → Frame n)
    (eq : ∀ A, Lift.tag (u A) = j) (hu : Lift.Syntax u)
    (hs : Lift.Syntax (fun A => (u A).substN (σ A))) (hv : Below (fun A => (v A).cost)) :
    Der (fun A => result G k ρ (u A) (σ A) (v A)) := by
  obtain ⟨src,hsrc,s⟩ := tagRead (n := n) hs (j := j) (fun A => (sameTag _ _).trans (eq A))
  obtain ⟨dst,hdst,d⟩ := tagRead (n := n) hu eq
  have same : Equal (fun A => if j = 1 then val (n := n) (form ((u A).substN (σ A)))
      else val (form (u A))) (fun A => val (form (u A))) := by
    by_cases l : j = 1
    · simp only [ite_eq_left l,memberFixed (u _) (σ _) ((eq _).trans l)]
      exact Equal.refl d.src
    · simp only [ite_eq_right l]
      exact Equal.refl d.src
  have h := leafBound G k ρ j hj (Frame.smallOfCost (w := v) hv) s.src d.src hsrc hdst
  have z := useLaw (useLaw (useLaw h s.cert) d.cert) same.cert
  have p (A : Aux.F) := atomRebuild (u A) (by rw [eq]; exact hj) (v A)
  simp only [result,p]
  exact z

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
