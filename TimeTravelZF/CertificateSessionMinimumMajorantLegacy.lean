import TimeTravelZF.CertificateSessionMinimumMajorantSub
import TimeTravelZF.CertificateSessionMinimumMajorantGate
import TimeTravelZF.CertificateSessionMinimumLegacyLiteral

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

namespace MinimumBody



open Arithmetic.Certificate
open Arithmetic.Certificate.Majorant
open MinimumFold.AmbientData.FramePack (readSlot)
variable {d : Nat}



namespace Legacy

abbrev Variant (D : Session) :=
  ∀ A, Proof [] (linked (Minimum.Gate.code A) (entry D A) (.var (n := 1) 0))

theorem boundedProof (D : Session) :
    ∃ p : Variant D, Below (fun A => Arithmetic.Certificate.arithmetic (p A)) := by
  exact GateTest.readGate _ _ _ _ _ _ _ _ _ _ _ _

def useProof (p : Variant D) (A : Aux.F) (t : Term n)
    (bound : Slot.formulaPeak (linked (Minimum.Gate.code A) (entry D A) (.var (n := 1) 0)) < slot.arity) :
    Procedure slot Δ (linked (Minimum.Gate.code A) (entry D A) t) := by
  let σ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have h := Procedure.fixed (slot := slot) (Γ := Δ) σ (p A) bound
  have sub : (linked (Minimum.Gate.code A) (entry D A) (.var 0)).subst σ =
      linked (Minimum.Gate.code A) (entry D A) t := by
    simp only [linked,matchesAt,Formula.subst,Term.subst_unary,Term.subst_one,hitSub]
    (subst_formulas Frozen.callAddress Collect.Shared.keyAt context trees target)
    all_goals simp only [Term.subst]
    all_goals rfl
  rw [← sub]
  exact h

theorem paidProof {p : Variant D} (hp : Below (fun A => Arithmetic.Certificate.arithmetic (p A)))
    {Γ : Aux.F → List (Formula n)} (t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A)))
    (lt : ∀ A, Slot.formulaPeak (linked (Minimum.Gate.code A) (entry D A) (.var (n := 1) 0)) < d) :
    Paid (d := d) (Γ := Γ) (X := fun A => linked (Minimum.Gate.code A) (entry D A) t)
      (fun A => useProof p A t (lt A)) := by
  let σ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have e (A : Aux.F) : (linked (Minimum.Gate.code A) (entry D A) (.var 0)).subst σ =
      linked (Minimum.Gate.code A) (entry D A) t := by
    simp only [linked,matchesAt,Formula.subst,Term.subst_unary,Term.subst_one,hitSub]
    (subst_formulas Frozen.callAddress Collect.Shared.keyAt context trees target)
    all_goals simp only [Term.subst]
    all_goals rfl
  have h := Paid.fixed (fun _ => σ) p lt hc hp (fun _ => .constant _)
  unfold useProof
  exact Paid.backAcross (fun A => (e A).symm) h _

end Legacy

abbrev RowsProof (k : Nat) := ∀ A, Proof [] (MinimumRows.law k A Term.var)

def applyRows {k : Nat} (p : RowsProof k) (A : Aux.F)
    (lt : Slot.formulaPeak (MinimumRows.law k A Term.var) < slot.arity)
    (σ : Fin 4 → Term n) : Procedure slot Δ (MinimumRows.law k A σ) := by
  rw [← MinimumRows.lawSub]
  exact .fixed σ (p A) lt

theorem paidRows {k : Nat} {p : RowsProof k}
    (hp : Below (fun A => Arithmetic.Certificate.arithmetic (p A)))
    {Γ : Aux.F → List (Formula n)} (σ : Fin 4 → Term n)
    (hc : Below (fun A => Certificate.context (Γ A)))
    (lt : ∀ A, Slot.formulaPeak (MinimumRows.law k A Term.var) < d) :
    Paid (d := d) (Γ := Γ) (X := fun A => MinimumRows.law k A σ)
      (fun A => applyRows p A (lt A) σ) := by
  have h := Paid.fixed (fun _ => σ) p lt hc hp (fun _ => .constant _)
  unfold applyRows
  exact Paid.backAcross (fun A => (MinimumRows.lawSub k A σ).symm) h _


end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
