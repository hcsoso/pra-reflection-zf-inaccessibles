import TimeTravelZF.CertificateGateSchema

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.GateCode
open Program Stopping PRLogic
open Inaccessible.Induction.Transfer
open Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Pattern (eval consEval numeralEval)
open Scan (cons)
open Aux Aux.Replay.Numeric
open TreeScan.Travel.Inputs
open TupleCode (binaryEval)
open Source.Quote (form)

variable {m : Nat}


open AddressCode (ctxCode)
open Coding
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate

def extend (u : Term 1) : Term 3 :=
  insert (.unary (Test.term u) (.var 0)) (.var 1)

def collect (u : Term 1) : Program 2 :=
  Lists.fold (Test.term (.numeral (program fallback))) (Test.term (extend u))

theorem collectEq {u : Term 1}
    (h : ∀ A, eval (Descend.single (formulaCode A)) u = program (Minimum.Gate.code A))
    (Γ : Ctx) :
    (collect u).eval (two (ctxCode Γ) 0) = program (chain Γ) := by
  unfold collect ctxCode chain
  induction Γ with
  | nil =>
    rw [listCode_nil,Lists.fold_nil,Minimum.Gate.chain]
    exact numeralEval (Descend.single 0) (program fallback)
  | cons A Γ ih =>
    rw [listCode_cons,Lists.fold_cons,ih,Minimum.Gate.chain]
    exact insertEq (ρ := three (formulaCode A) (program (chain Γ)) 0)
      (x := .unary (Test.term u) (.var 0)) (z := .var 1)
      (a := Minimum.Gate.code A) (c := chain Γ) (h A) rfl

/-- The order and multiplicities of the least-number bodies are preserved. -/
theorem compile : ∃ f : Program 2, ∀ Γ : Ctx,
    f.eval (two (ctxCode Γ) 0) = program (chain Γ) := by
  obtain ⟨u,h⟩ := singleGate
  exact ⟨collect u,collectEq h⟩

theorem fromCatalogue {n : Nat} {I : Type} {ρ : I → Fin n → Nat}
    {M : I → Funded.Model} (k : Nat) (x : Term n)
    (h : ∀ i, eval (ρ i) x = ctxCode (M i).catalogue) :
    ∃ y : Term n, ∀ i, eval (ρ i) y = program (legacyGate (M i) k) := by
  obtain ⟨f,e⟩ := compile
  refine ⟨wrap k (.binary f x .zero),fun i => wrapEq k (M i) ?_⟩
  rw [binaryEval,h,Traversal.zero]
  exact e _

end TimeTravelZF.Arithmetic.Certificate.GateCode