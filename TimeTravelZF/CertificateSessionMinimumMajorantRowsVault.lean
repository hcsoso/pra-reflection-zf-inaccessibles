import TimeTravelZF.CertificateSessionMinimumMajorantVaultCombine
import TimeTravelZF.CertificateSessionMinimumMajorantRowsAnswer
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



open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Minimum.Reply (indexOf)

theorem answerGuard (G : TagReturn.Guard) : VaultBound.guardRule G := by
  intro s t x c
  let w := Annotation.frame t
  let v (A : Aux.F) : Frame 4 :=
    ⟨Minimum.Reply.base w,indexOf w,x,Service.Least.alignedTree A t x c,
      .zero,.zero,s,.zero,.zero,.zero,.zero⟩
  have h : Frame.Small v := by
    constructor <;> simp only [v] <;> first
      | exact Below.generated (Produces.retained t x c)
      | exact Below.constant _
  exact (answer G 0 (.zero 2) h).1

theorem answerMobile (k : Nat) : VaultBound.mobileRule k := by
  intro N table p b log labels tape t x c
  let w := Annotation.frame t
  let v (A : Aux.F) : Frame 4 :=
    ⟨Minimum.Reply.base w,indexOf w,x,Service.Least.alignedTree A t x c,
      N,Nested.world table p b,snapshot k p b,Travel.pair log (size log),labels,tape,size tape⟩
  have h : Frame.Small v := by
    constructor <;> simp only [v] <;> first
      | exact Below.generated (Produces.retained t x c)
      | exact Below.constant _
  exact (answer Left.ReserveCheck.packetGuard k (Nested.test k) h).2

end LiftRows

theorem vaultBound (k : Nat) : Der (branchLaw vaultPart k) :=
  VaultBound.assemble k (LiftRows.answerMobile k) (LiftRows.answerGuard _) (LiftRows.answerGuard _)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
