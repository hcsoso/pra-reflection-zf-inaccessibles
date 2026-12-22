import TimeTravelZF.CertificateSessionMinimumMajorantComposition
import TimeTravelZF.CertificateSessionMinimumOpaqueLiteral
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData modeAt)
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


namespace Opaque
open Legacy (binary binaryEq liftTest)


open Arithmetic.Certificate Arithmetic.Certificate.Majorant
open MinimumFold.AmbientData.FramePack (readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula n)}

theorem liftBound (a t : Term n) {f : Aux.F → Program 2} (hf : Majorant.Priced f)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    RowBound (Γ := Γ) (Z := fun A => .eq (.ternary (liftTest (f A)) a t .zero) (.binary (f A) a t))
      (fun A => lifted (f A) a t) := by
  let σ := triple a t .zero
  have hs : ∀ i, Small (fun _ => σ i) := fun _ => .constant _
  have pt := fun j => RowBound.projecting (σ := fun _ => σ) j hc hs
  exact RowBound.binary (σ := fun _ => σ) hf hs (pt 0) (pt 1)

theorem virtualPaid (gt : 3 < d) (a t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => .eq (.binary (virtual (channels A)) a t) (result (channels A) t))
      (fun A => virtualEq gt (channels A) a t) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  have hs : ∀ i, Small (fun _ => σ i) := fun _ => .constant _
  have pt := RowBound.projecting (σ := fun _ => σ) 1 hc hs
  have data := RowBound.unary (f := fun _ => .rightCode) (.constant _) hs
    (RowBound.unary (f := fun _ => .rightCode) (.constant _) hs pt)
  have more := RowBound.unary (f := fun _ => .rightCode) (.constant _) hs data
  have data₁ := RowBound.unary (f := fun _ => .leftCode) (.constant _) hs data
  have left := RowBound.binary (f := fun _ => .pairCode) (.constant _) hs
    (RowBound.unary (f := fun _ => .leftCode) (.constant _) hs data₁)
    (RowBound.unary (f := fun _ => .leftCode) (.constant _) hs more)
  have right := RowBound.unary (f := fun _ => .leftCode) (.constant _) hs
    (RowBound.unary (f := fun _ => .rightCode) (.constant _) hs more)
  exact Paid.small gt (RowBound.binary (pricedProgram selectorGen) hs left right)

theorem atTestPaid (gt : 3 < d) (D : Session) (a t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => .eq (.ternary (source D A).check a t .zero) (result (channels A) t))
      (fun A => atTest gt D A a t) := by
  have price : Majorant.Priced (fun A => virtual (channels A)) :=
    (Below.constant 3).join ((Below.constant 2).join ((pricedProgram selectorGen).join (.constant _)))
  exact Paid.chainEq gt (Paid.small gt (liftBound a t price hc)) (virtualPaid gt a t hc)

theorem physicalPaid (gt : 3 < d) (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    (i v z t g : Term n) (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => .eq (.ternary (physical (channels A)) i (Travel.pair v (offer z t)) g)
        (result (channels A) t))
      (fun A => physicalEq gt lt (channels A) i v z t g) := by
  let x := Travel.pair v (offer z t)
  let σ := triple i x g
  have hs : ∀ i, Small (fun _ => σ i) := fun _ => .constant _
  have pt := RowBound.projecting (σ := fun _ => σ) 1 hc hs
  have one := RowBound.unary (f := fun _ => .rightCode) (.constant _) hs pt
  have two := RowBound.unary (f := fun _ => .rightCode) (.constant _) hs one
  have three := RowBound.unary (f := fun _ => .rightCode) (.constant _) hs two
  have raw := RowBound.unary (f := fun _ => .rightCode) (.constant _) hs
    (RowBound.unary (f := fun _ => .leftCode) (.constant _) hs three)
  have keys := RowBound.unary (f := fun _ => .leftCode) (.constant _) hs
    (RowBound.unary (f := fun _ => .rightCode) (.constant _) hs raw)
  have code := RowBound.unary (f := fun _ => .leftCode) (.constant _) hs raw
  have step := Paid.second lt (Paid.refl (x := fun _ => x) gt hc (.constant _))
  have body := Paid.second lt (Paid.first lt (Paid.second lt (Paid.second lt step)))
  exact Paid.applyTwo (σ := fun _ => σ) gt (pricedProgram selectorGen) hs
    (Paid.chainEq gt (Paid.small gt keys) (Paid.first lt (Paid.second lt body)))
    (Paid.chainEq gt (Paid.small gt code) (Paid.first lt body))


theorem liftedPaid (gt : 3 < d) (D : Session) (a t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => .eq (.binary (binary (source D A).next) a t) (.binary (entry D A).next a t))
      (fun A => .small gt ((binaryEq (liftTest (entry D A).next) a t).eqTrans (lifted _ a t))) := by
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  have hs : ∀ i, Small (fun _ => σ i) := fun _ => .constant _
  have pt := fun j => RowBound.projecting (σ := fun _ => σ) j hc hs
  have zero : RowBound (Γ := Γ)
      (Z := fun _ => .eq (.app (constNat 2 0) σ) (.numeral 0)) (fun _ => .numeral σ 0) :=
    Below.annotate hc (.constant _) 8 (.constant 0)
  have price : Majorant.Priced (fun A => (entry D A).next) :=
    Below.compiled (Below.generated (nextTerm D (.var 0) (.var 1)))
  have left := RowBound.ternary (σ := fun _ => σ) (pricedProgram (nextGen D)) hs (pt 0) (pt 1) zero
  exact Paid.small gt (RowBound.chain left (liftBound a t price hc))

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
