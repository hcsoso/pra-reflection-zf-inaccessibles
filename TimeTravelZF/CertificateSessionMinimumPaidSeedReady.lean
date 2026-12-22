import TimeTravelZF.CertificateSessionMinimumPaidSeedWith
import TimeTravelZF.CertificateSessionMinimumPaidSeedMembers
import TimeTravelZF.CertificateSessionMinimumPaidSeedLoad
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


theorem minimumReadyPaid (room : SeedRoom D.k (readSlot n d parameter))
    (ret : Guarded.Return.Room D.k (readSlot n d parameter))
    {itemsLaw : ∀ A, Procedure (readSlot n d parameter) (Γ A) (MinimumRows.law D.k A (D.minimumArgs a table t))}
    {state : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.waitingState a table t)}
    {gate : ∀ A, Procedure (readSlot n d parameter) (Γ A) (Service.Least.Search.bodyMatches A
      (branchArgument t) (branchProofs t) (branchFormula t))}
    {obs : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.minimumObserved a (.unary .succ (clock t))
      (message (originAt t) (D.minimumOutput A a t)))}
    {cargo : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.branchCargo a table t)}
    (hs : Paid state) (hg : Paid gate) (ho : Paid obs) (hc : Paid cargo)
    (hrows : Paid itemsLaw) :
    Paid (Γ := Γ) (X := fun A => D.observedReady a table (originAt t) (D.minimumOutput A a t))
      (fun A => minimumReadyWith (D := D) (a := a) (table := table) (t := t)
        room ret A (itemsLaw A) (state A) (gate A) (obs A) (cargo A)) := by
  let gt := room.wide
  have start := paidReloaded (D := D) (a := a) (table := table) (t := t)
    gt hs.conjRight.conjRight
  have items := (hrows.impElim start).impElim hg
  have old := hs.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have book := Paid.join gt old.conjLeft.conjRight.conjRight.conjRight.conjLeft old.conjRight.conjLeft
  have data := paidLoad (D := D) (a := a) (table := table) (r := fun A => D.minimumOutput A a t) gt
    hs.conjLeft.conjRight.conjLeft.conjLeft hs.conjRight.conjLeft book hc items
  have row := hs.conjLeft.conjRight.conjLeft
  have one := row.conjRight.conjRight.conjRight.conjRight.conjLeft
  have refl := Paid.refl (x := fun _ => Term.one) gt hs.ctx (Below.constant _)
  have grade := Paid.bound gt (Paid.symm gt one) refl (paidReflexive gt hs.ctx)
  have pair := (paidMembers ret.memberBound hs.ctx).impElim refl
  exact Paid.join gt data.conjLeft (Paid.join gt data.conjRight.conjRight
    (Paid.join gt grade (Paid.join gt pair.conjRight.conjRight (Paid.join gt pair.conjRight.conjLeft ho))))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
