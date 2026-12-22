import TimeTravelZF.CertificateSessionMinimumMajorantEquiv
import TimeTravelZF.CertificateSessionMinimumMajorantOutputs
import TimeTravelZF.CertificateSessionMinimumPriceWidth
import TimeTravelZF.CertificateSessionMinimumCapacity
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 180000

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



namespace Selector
open Slot.MinimumSize
open Collect.Shared.Reentry.MinimumRows.Size

def law (A : Aux.F) :=
  Gates.relates (MinimumBody.schema (channels A)) (.app (selector (channels A)) Term.var)

abbrev Variant := ∀ A, Proof [] (law A)

theorem fieldSmall {f : Aux.F → Program 1} (h : GateCode.Generates f) :
    Majorant.Small (fun A => Term.unary (n := n) (f A) .zero) :=
  Below.generated (MinimumRebuildCode.Produces.unary h (.fixed .zero))

theorem boundedProof : ∃ p : Variant, Below (fun A => Arithmetic.Certificate.arithmetic (p A)) := by
  have q := fieldSmall (n := 2) (f := fun A => (channels A).question) GateCode.question
  have r := fieldSmall (n := 2) (f := fun A => (channels A).receiver) GateCode.receiver
  have p := fieldSmall (n := 2) (f := fun A => (channels A).parameters) GateCode.parameters
  let a := fst (.var (n := 2) 0)
  let b := snd (.var (n := 2) 0)
  let z := selectedKey a b (.var 1)
  let w := Annotation.frame (note z)
  let ns := Env.nums w
  have u := (Majorant.Equal.binary .nodeCode (.refl r)
    (.binary (Lists.transform Minimum.entryCode)
      (.fixed (.refl (Grid.indices (Script.Scan.hd ns)))) (.refl p))).src
  exact GateTest.fourLaw (x0 := fun _ => Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.source z) (.constant _) q
    (x2 := fun _ => fst w) (.constant _) (x3 := fun _ => .numeral 2) (.constant _)
    (x4 := fun _ => ns) (.constant _)
    (x5 := fun _ => TreeScan.push (Script.Scan.hd ns) (Script.Scan.tl ns)) (.constant _)
    (x6 := fun _ => savedCtx z) (.constant _) u

theorem size (A : Aux.F) (gt : 12 < d) (h : Slot.peak (selector (channels A)) < d) :
    Slot.formulaPeak (law A) < d := by
  have s : score (MinimumBody.schema (channels A)) = weight (selector (channels A)) := by
    simp only [selector,MinimumBody.schema,MinimumBody.hit,MinimumBody.row,score,andWeight,eqWeight]
  have w := Nat.max_lt.mpr ⟨gt,h⟩
  have u : cost (Term.app (selector (channels A)) Term.var) < d := by
    change max 12 (max 2 (max (Slot.peak (selector (channels A))) (max 0 (max 0 0)))) < d
    omega
  have one : cost (Term.one (n := 2)) < d := by
    exact Nat.lt_of_le_of_lt (by decide : cost (Term.one (n := 2)) ≤ 12) gt
  apply Nat.lt_of_le_of_lt (scoreBound _)
  simp only [law,Gates.relates,score,s]
  unfold weight
  omega

theorem width (D : Session) (h : Opaque.priceWidth D.k ≤ d) (A : Aux.F) :
    Slot.formulaPeak (law A) < d := by
  have pr := (Opaque.priceRoom (D := D) h A).physical
  have virtual : Slot.peak (selector (channels A)) < d :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) pr
  have rest := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_right ..) h)
  have u := Nat.lt_of_le_of_lt (Nat.le_max_right ..) rest
  have j := Nat.lt_of_le_of_lt (Nat.le_max_right ..) u
  exact size A (Nat.lt_of_le_of_lt (Nat.le_max_left ..) j) virtual

end Selector
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
