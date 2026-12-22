import TimeTravelZF.CertificateSessionMinimumSeedEnd
import TimeTravelZF.CertificateSessionMinimumMajorantAdapter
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

/-- The bound covers any checked proof of the requested entry. -/
def sufficient (h : reserveFor b.k ≤ b.reserve) :=
  ∀ (A : Aux.F) (p : Nat),
    Limit b.scheme (b.ready h) (.var 2) (.var 1) (.var 0) B A p

theorem keeps (h : reserveFor b.k ≤ b.reserve) (compiled : b.C.Fueled b.session)
    (r : Encodes b.raw) (fits : b.sufficient B h)
    (F : OpenData 33) : Encodes ((b.install B).selected F) := by
  intro m A ok
  exact chosenLimit (D := b.session) (C := b.C) (d := b.width) (m := 33)
    (.var 2) (.var 1) (.var 0) (Inaccessible.Induction.language b.k) B F.build b.raw
    (b.ready h) rfl compiled (r m A ok) (fun U _ => b.priced h U) (fun U _ => fits U _)

theorem keepsBoth (h : reserveFor b.k ≤ b.reserve) (compiled : b.C.Fueled b.session)
    (r : Encodes b.raw) (fits : b.sufficient B h)
    (H V : OpenData 33) : Encodes (((b.install B).screened H).selected V) :=
  let c := (b.install B).screened H
  c.keeps B h compiled (b.keeps B h compiled r fits H) fits V

theorem agreesBoth (h : reserveFor b.k ≤ b.reserve)
    (compiled : b.C.Fueled b.session) (r : Encodes b.raw) (fits : b.sufficient B h)
    (H F : OpenData 33) :
    Synchronized (searchPorts b.k b.C b.ports (((b.install B).screened H).selected F)) b.k := by
  intro m A ok
  have hx := b.keepsBoth B h compiled r fits H F m A ok
  have e : eval (two m A.code) (b.C.gateSearch.symbol (((b.install B).screened H).selected F) (fuel b.k)) =
      Arithmetic.Certificate.program (GateCode.chain (Funded.model A ok).catalogue) := by
    rw [Search.symbol,TupleCode.binaryEval,hx]
    exact Search.legacyEq (compiled (.zero 1)).gate _ _
  exact ⟨e,GateCode.wrapEq b.k (Funded.model A ok) (RootCode.gateEval _ e)⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
