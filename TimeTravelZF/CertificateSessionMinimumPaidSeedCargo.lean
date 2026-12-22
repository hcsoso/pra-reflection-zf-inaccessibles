import TimeTravelZF.CertificateSessionMinimumReady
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


open MinimumFold.AmbientData.FramePack (good)
open MinimumFold.AmbientData (decoder)

theorem paidConstant {X : Formula n} (p : Procedure (readSlot n d parameter) Δ X) :
    Paid (d := d) (Γ := fun _ => Δ) (X := fun _ => X) (fun _ => p) := by
  refine ⟨Below.constant _,Below.constant _,?_⟩
  let z := (p.run (good n d parameter) ((decoder n).env parameter)
    ((decoder n).scope (Δ := []) parameter)).code
  obtain ⟨f,hf⟩ := majorize (Test.term z)
  refine ⟨f,fun A u => ?_⟩
  exact hf _ (Stopping.two (formulaCode A) u) (fun i => Fin.cases (Nat.le_max_left ..)
    (Fin.cases (Nat.le_max_right ..) (fun j => Fin.elim0 j)) i)

theorem fixedCargoPaid (room : SeedRoom D.k (readSlot n d parameter)) :
    Paid (d := d) (Γ := fun _ => [D.waitingState a table t]) (X := fun _ => D.branchCargo a table t)
      (fun _ => waitCargo (D := D) (a := a) (table := table) (t := t) room
        (.conjLeft (.logical (.premise .zero)))) :=
  paidConstant _

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
