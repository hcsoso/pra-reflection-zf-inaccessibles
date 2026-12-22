import TimeTravelZF.CertificateSessionMinimumPhysicalChoose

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


def Encodes (x : Term 2) :=
  ∀ m (A : Signed.Formula) (ok : A.arity ≤ m),
    eval (two m A.code) x = ctxCode (Funded.model A ok).catalogue

theorem hasInput : ∃ x, Encodes x := by
  obtain ⟨u,r⟩ := Uniform.readProgram
  exact ⟨catalogue (OpenCode.assemble u),
    fun m A ok => catalogueEq ok (OpenCode.addressEq ok (r m A ok))⟩

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody

namespace Setup
variable (b : Setup) (B : Program 2)

def limit (h : reserveFor b.k ≤ b.reserve) :=
  ∀ (A : Aux.F) (p : Nat),
    Opaque.Restart.Bound b.scheme (b.ready h) (.var 2) (.var 1) (.var 0) B A p

theorem actual (h : reserveFor b.k ≤ b.reserve)
    (compiled : b.C.Fueled b.session) (r : Encodes b.raw) (fits : b.limit B h)
    (F : OpenData 33) : Encodes ((b.install B).selected F) :=
  fun m A ok => b.retains B h F compiled (r m A ok) (fun U _ => fits U _)

theorem agrees (h : reserveFor b.k ≤ b.reserve)
    (compiled : b.C.Fueled b.session) (r : Encodes b.raw) (fits : b.limit B h)
    (F : OpenData 33) :
    Synchronized (searchPorts b.k b.C b.ports ((b.install B).selected F)) b.k := by
  intro m A ok
  have hx := b.actual B h compiled r fits F m A ok
  have e : eval (two m A.code) (b.C.gateSearch.symbol ((b.install B).selected F) (fuel b.k)) =
      Arithmetic.Certificate.program (GateCode.chain (Funded.model A ok).catalogue) := by
    rw [Search.symbol,TupleCode.binaryEval,hx]
    exact Search.legacyEq (compiled (.zero 1)).gate _ _
  exact ⟨e,GateCode.wrapEq b.k (Funded.model A ok) (RootCode.gateEval _ e)⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
