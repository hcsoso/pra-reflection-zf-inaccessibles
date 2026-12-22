import TimeTravelZF.CertificateSessionMinimumMajorantOperations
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


theorem paidReloaded (gt : 3 < d)
    {p : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.reloaded a table t)}
    (h : Paid p) :
    Paid (Γ := Γ) (fun A => reloadedItems (D := D) (a := a) (table := table) (t := t) gt (p A)) := by
  have book := h.conjLeft.conjLeft.conjRight
  have checks := book.conjRight.conjRight
  have deep := checks.conjRight.conjRight
  have vault := h.conjLeft.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight
  exact Paid.join gt book.conjLeft (Paid.join gt checks.conjLeft (Paid.join gt deep vault))

theorem paidLoad (gt : 3 < d) {r : Aux.F → Output n}
    {p : ∀ A, Procedure (readSlot n d parameter) (Γ A)
      (Inputs.passes (checks D.k D.policy) (r A).time (packed D.fuel D.k a))}
    {s : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.outputLabel a (r A))}
    {u : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.outputBook a (r A))}
    {c : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.outputCargo a table (r A))}
    {i : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.outputItems a table (r A))}
    (passed : Paid p) (sync : Paid s) (audit : Paid u) (cargo : Paid c) (items : Paid i) :
    Paid (Γ := Γ) (X := fun A => pages D a table (r A))
      (fun A => loadOutput (D := D) (a := a) (table := table) (r := r A) gt
        (p A) (s A) (u A) (c A) (i A)) := by
  have header := Paid.join gt passed (Paid.join gt sync.conjLeft (Paid.join gt sync.conjRight
    (Paid.join gt audit.conjLeft cargo.conjRight.conjLeft.conjLeft)))
  have records := Paid.join gt header (Paid.join gt cargo.conjLeft.conjRight.conjLeft cargo.conjLeft.conjLeft.conjLeft)
  have journal := audit.conjRight
  have fresh := Paid.join gt cargo items
  have files := Paid.conjLeft (Paid.conjLeft fresh)
  have rowsOK := Paid.conjRight fresh
  have book := Paid.conjRight (Paid.conjLeft files)
  have scan := Paid.conjRight (Paid.conjRight files)
  have tail := Paid.conjRight rowsOK
  have funds := Paid.conjRight (Paid.conjRight (Paid.conjRight (Paid.conjLeft fresh)))
  have reserve := Paid.conjLeft funds
  exact Paid.join gt (Paid.join gt
    (Paid.join gt (Paid.join gt (.conjLeft records)
      (Paid.join gt journal (.conjRight (.conjRight records))))
      (Paid.join gt (.conjLeft rowsOK) (Paid.join gt (.conjLeft book)
        (Paid.join gt (.conjLeft tail) (Paid.join gt (.conjRight book) (.conjLeft (.conjRight tail)))))))
    (Paid.join gt (.conjRight scan) (Paid.join gt (.conjLeft reserve)
      (Paid.join gt (.conjLeft (.conjRight reserve)) (Paid.join gt (.conjRight (.conjRight reserve))
        (Paid.join gt (.conjLeft (.conjRight funds)) (Paid.join gt (.conjRight (.conjRight funds))
          (Paid.join gt (.conjLeft scan) (.conjRight (.conjRight tail))))))))))
    (.conjLeft (.conjRight (.conjLeft fresh)))



end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
