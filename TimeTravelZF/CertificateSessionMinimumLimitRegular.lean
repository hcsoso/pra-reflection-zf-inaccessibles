import TimeTravelZF.CertificateSessionMinimumSeedAdvance
import TimeTravelZF.CertificateSessionMinimumMajorantAssemble
import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementApply
import TimeTravelZF.CertificateSessionMinimumMajorantRowsVault
import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularBound
import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureInverse
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route
open Pattern (eval)
open AddressCode (ctxCode)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate


open Parameter.Slot (Ports)
open Catalogue
open MinimumFold (Search)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger



open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody
open Opaque.Restart (Limit chosenLimit)
namespace Setup
variable (b : Setup) (B : Program 2)
set_option maxHeartbeats 300000
set_option maxRecDepth 6000


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry

theorem limitOfRegular (h : reserveFor b.k ≤ b.reserve)
    (hr : Majorant.Der (MinimumRows.branchLaw MinimumRows.regularPart b.k)) :
    ∃ B, b.sufficient B h := by
  have pr := Nat.le_trans (Nat.max_le.mp (Nat.max_le.mp h).2).2 b.reserved
  exact Opaque.Restart.hasLimit (b.ready h) pr (.var 2) (.var 1) (.var 0) b.scheme
    (MinimumRows.proofFromParts b.k hr (MinimumRows.vaultBound b.k))

theorem synchronizedOfRegular (h : reserveFor b.k ≤ b.reserve)
    (hr : Majorant.Der (MinimumRows.branchLaw MinimumRows.regularPart b.k))
    (compiled : b.C.Fueled b.session) (r : Encodes b.raw) :
    ∃ B, b.sufficient B h ∧ ∀ H V, Synchronized
      (searchPorts b.k b.C b.ports (((b.install B).screened H).selected V)) b.k := by
  obtain ⟨B,hB⟩ := b.limitOfRegular h hr
  exact ⟨B,hB,b.agreesBoth B h compiled r hB⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
