import TimeTravelZF.CertificateSessionMinimumMajorantResume
import TimeTravelZF.CertificateSessionMinimumMajorantPaid
import TimeTravelZF.CertificateSessionMinimumRebuildCodeTerms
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


open Arithmetic.Certificate
open Arithmetic.Certificate.Majorant
open MinimumFold.AmbientData.FramePack (readSlot)
open MinimumRebuildCode (Produces)
variable {d : Nat} {Γ : Aux.F → List (Formula n)}


theorem paidMembers (lt : Slot.formulaPeak Guarded.Return.membersSchema < d)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => Guarded.Return.membersForm (Minimum.goal A) (Exit.neg (Minimum.goal A)) .one)
      (fun A => Guarded.Return.members lt (Minimum.goal A) (Exit.neg (Minimum.goal A)) .one) := by
  let σ (A : Aux.F) : Fin 3 → Term n := Fin.cases (Minimum.goal A)
    (Fin.cases (Exit.neg (Minimum.goal A)) (Fin.cases .one Fin.elim0))
  have h : ∀ i, Small (fun A => σ A i) := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
    · exact Below.generated Produces.goal
    · exact Below.generated (Produces.bin .nodeCode (.fixed (.numeral 8)) Produces.goal)
    · exact Below.constant _
  have base := Paid.fixedLaw (Γ := Γ) (Z := Guarded.Return.membersSchema) σ
    (Guarded.Return.membersProof _ _ _) lt hc h
  have eq (A : Aux.F) : Guarded.Return.membersSchema.subst (σ A) =
      Guarded.Return.membersForm (Minimum.goal A) (Exit.neg (Minimum.goal A)) .one := by
    simp only [Guarded.Return.membersSchema,Guarded.Return.membersForm,Internal.lower,Travel.mem,
      TreeScan.push,Term.subst_one,Term.subst_zero,Formula.subst,Term.subst_binary,Term.subst]
    rfl
  refine ⟨hc,?_,?_⟩
  · exact base.form.congr (fun A => by rw [eq A]; exact Nat.le_refl _)
  obtain ⟨b,hb⟩ := base.cost
  refine ⟨b,fun A z => ?_⟩
  unfold Guarded.Return.members
  dsimp only
  erw [procCast (eq A)]
  exact hb A z

theorem paidReflexive (gt : 3 < d) (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ) (X := fun _ => Internal.lower .one .one)
      (fun _ => Service.reflexive gt .one) := by
  let X := Internal.lower (.var (n := 1) 0) (.var 0)
  let f : Fin 1 → Term n := Fin.cases .one Fin.elim0
  have s : Slot.formulaPeak X < 4 := by decide
  have base := Paid.fixedLaw (Γ := Γ) (Z := X) (fun _ => f) (withinSelf _)
    (Nat.lt_of_lt_of_le s gt) hc (fun _ => Below.constant _)
  have eq : X.subst f = Internal.lower .one .one := by
    simp only [X,Internal.lower,Formula.subst,Term.subst_binary,Term.subst]
    rfl
  refine ⟨hc,Below.constant _,?_⟩
  obtain ⟨b,hb⟩ := base.cost
  refine ⟨b,fun A z => ?_⟩
  unfold Service.reflexive
  dsimp only
  erw [procCast eq]
  exact hb A z

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
