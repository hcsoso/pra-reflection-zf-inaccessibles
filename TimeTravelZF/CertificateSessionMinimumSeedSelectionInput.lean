import TimeTravelZF.CertificateSessionMinimumCommonLimit
import TimeTravelZF.CertificateSessionMinimumSeedSelectionMinimum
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


open TreeScan.Travel (cat)
def suffix (L : Ctx) := Term.numeral (n := 2) (ctxCode L)

theorem prefixInput : ∃ x, Encodes (cat x (suffix Index.bodies)) := by
  obtain ⟨u,r⟩ := Uniform.readProgram
  refine ⟨.binary roots (requests (OpenCode.assemble u)) .zero,?_⟩
  exact fun m A ok => catalogueEq ok (OpenCode.addressEq ok (r m A ok))

variable (L : Ctx)
theorem preserveInput (h : reserveFor b.k ≤ b.reserve) (compiled : b.C.Fueled b.session)
    (fits : b.sufficient B h) (F : OpenData 33) (xs : Term 2)
    (r : Encodes (cat xs (suffix L))) :
    Encodes (cat ((b.install B).testedPrefix L F xs) (suffix L)) := by
  intro m A ok
  let ρ := two m A.code
  have hx := r m A ok
  have yes : eval ρ (Candidate.flag (Candidate.check b.scheme (b.install B).restart)
      (Pack.program b.k b.C F.build) (cat xs (suffix L)) Pack.input) = 1 := by
    unfold ρ
    rw [Candidate.flag,TupleCode.binaryEval,hx]
    exact Opaque.Restart.packedLimit (D := b.session) (C := b.C) (d := b.width) (m := 33)
      (.var 2) (.var 1) (.var 0) (Inaccessible.Induction.language b.k) B F.build (cat xs (suffix L))
      (b.ready h) rfl compiled (fun U _ => b.priced h U) (fun U _ => fits U _)
  have e : eval (two m A.code) ((b.install B).testedPrefix L F xs) = eval (two m A.code) xs :=
    RootCode.guarded ρ xs .zero yes
  rw [cat,TupleCode.binaryEval,e]
  rw [cat,TupleCode.binaryEval] at hx
  exact hx

theorem synchronizedInput (h : reserveFor b.k ≤ b.reserve) (compiled : b.C.Fueled b.session)
    (fits : b.sufficient B h) (r : Encodes (cat b.raw (suffix L))) (H V : OpenData 33) :
    Synchronized (searchPorts b.k b.C b.ports ((b.install B).entire H L V)) b.k := by
  have both : Encodes ((b.install B).entire H L V) :=
    b.preserveInput B L h compiled fits V _ (b.preserveInput B L h compiled fits H _ r)
  intro m A ok
  have hx := both m A ok
  have e : eval (two m A.code) (b.C.gateSearch.symbol ((b.install B).entire H L V) (fuel b.k)) =
      Arithmetic.Certificate.program (GateCode.chain (Funded.model A ok).catalogue) := by
    rw [Search.symbol,TupleCode.binaryEval,hx]
    exact Search.legacyEq (compiled (.zero 1)).gate _ _
  exact ⟨e,GateCode.wrapEq b.k (Funded.model A ok) (RootCode.gateEval _ e)⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
