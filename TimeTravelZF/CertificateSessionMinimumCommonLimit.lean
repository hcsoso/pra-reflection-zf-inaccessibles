import TimeTravelZF.CertificateSessionMinimumLimitRegular
import TimeTravelZF.CertificateSessionMinimumMajorantRowsUnderBinder
import TimeTravelZF.CertificateSessionMinimumMajorantRowsShifting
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


/-- One primitive recursive bound covers all catalogue entries, at all
    parameter values. Both checks can use it before either template is chosen. -/
theorem commonLimit (h : reserveFor b.k ≤ b.reserve) :
    ∃ B, b.sufficient B h :=
  b.limitOfRegular h (MinimumRows.regularBoundWith b.k
    MinimumRows.AgreementCost.opening (MinimumRows.AgreementCost.shifting 4))

theorem commonCatalogue (h : reserveFor b.k ≤ b.reserve)
    (compiled : b.C.Fueled b.session) (r : Encodes b.raw) :
    ∃ B, b.sufficient B h ∧ ∀ H V, Synchronized
      (searchPorts b.k b.C b.ports (((b.install B).screened H).selected V)) b.k := by
  obtain ⟨B,hB⟩ := b.commonLimit h
  exact ⟨B,hB,b.agreesBoth B h compiled r hB⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
