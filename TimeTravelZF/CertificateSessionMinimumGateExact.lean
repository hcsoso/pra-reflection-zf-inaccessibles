import TimeTravelZF.CertificateSessionMinimumGateBind
import TimeTravelZF.CertificateSessionMinimumGuards
import TimeTravelZF.CertificateJournalFields
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Catalogue
open Program Stopping Coding PRLogic
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Lowering
open Inaccessible.Induction.Transfer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route
open Pattern (eval)
open AddressCode (ctxCode)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate


open Parameter.Slot (Ports)
open Uniform.Fields (cataloguePorts)
open MinimumFold (Search)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

/-- The search and the credit check use the same list of bodies. -/
def synchronized (S : Search 1) (k : Nat) (P : Ports) (xs params : Term 2) : Ports :=
  cataloguePorts k P (S.guarded.symbol xs params)

def Synchronized (P : Ports) (k : Nat) :=
  ∀ (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m),
    eval (two m A.code) (P.unary 1) = program (GateCode.chain (Funded.model A ok).catalogue) ∧
    eval (two m A.code) (P.unary 0) = program (legacyGate (Funded.model A ok) k)

theorem synchronizedEq (S : Search 1) (k : Nat) (P : Ports) (xs params : Term 2)
    (valid : ∀ Γ : Ctx, ∀ p : Nat, S.guarded.machine.eval (two (ctxCode Γ) p) = program (GateCode.chain Γ))
    (actual : ∀ m (A : Signed.Formula) (ok : A.arity ≤ m),
      eval (two m A.code) xs = ctxCode (Funded.model A ok).catalogue) :
    Synchronized (synchronized S k P xs params) k := by
  intro m A ok
  have e : eval (two m A.code) (S.guarded.symbol xs params) =
      program (GateCode.chain (Funded.model A ok).catalogue) := by
    rw [Search.symbol,TupleCode.binaryEval,actual m A ok]
    exact valid _ _
  exact ⟨e, GateCode.wrapEq k (Funded.model A ok) (RootCode.gateEval _ e)⟩

theorem synchronizedSearch :
    ∃ (S : Search 1) (xs : Term 2), ∀ k P params,
      Synchronized (synchronized S k P xs params) k := by
  obtain ⟨u,r⟩ := Uniform.readProgram
  obtain ⟨S,valid⟩ := Search.compileLegacy
  exact ⟨S, catalogue (OpenCode.assemble u), fun k P params =>
    synchronizedEq S k P _ params valid (fun m A ok => catalogueEq ok (OpenCode.addressEq ok (r m A ok)))⟩

/-- The gate used by the external family equality is the very same
    channel as in the compiled controller, including on the empty list. -/
theorem fieldsFor (k : Nat) (P : Ports) (h : Synchronized P k) :
    ∃ z : Uniform.Fields, Uniform.Matches k z ∧ z.test = P.unary 0 := by
  obtain ⟨root,hr⟩ := Uniform.rootSymbols
  obtain ⟨scanner,hs⟩ := Uniform.controllerSymbols k
  refine ⟨Uniform.assembleFields k (root k) (P.unary 0) scanner, ?_, rfl⟩
  intro m A ok
  refine ⟨hr k m A ok,(h m A ok).2,?_⟩
  exact JournalCode.journalEq (hs m A ok) (Layout.symbolEval k m (Funded.model A ok))
    (Layout.slotsFor k (Uniform.Fields.mk (root k) (P.unary 0) .zero).input)

end TimeTravelZF.Arithmetic.Certificate.Catalogue
