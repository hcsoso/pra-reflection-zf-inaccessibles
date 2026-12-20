import TimeTravelZF.CertificateCatalogue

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

def roots : Program 2 := Lists.transform (leftCode.apply₁ (.proj 0))

theorem rootsEq (l : List Lookup.Entry) :
    roots.eval (two (listCode entry l) 0) = ctxCode (l.map Prod.fst) := by
  refine Lists.eval_transform _ entry formulaCode Prod.fst 0 ?_ l
  intro e
  rw [app₁,project,first₂,eval_leftCode,entry,unpair_pair]

def requests (x : Term 2) := Term.unary scan (.unary Quotation.lowered x)
def catalogue (x : Term 2) := Term.binary Lists.append (.binary roots (requests x) .zero)
    (.numeral (ctxCode Index.bodies))

variable {A : Signed.Formula} {m : Nat} {x : Term 2}
theorem requestsEq (ok : A.arity ≤ m)
    (h : eval (two m A.code) x = program (BookCode.address A ok)) :
    eval (two m A.code) (requests x) =
      listCode entry (Volume.requests (Matrix.book A ok)) := by
  rw [requests,GroupCode.unaryEval,GroupCode.unaryEval,h]
  unfold TupleCode.call BookCode.address
  rw [Quotation.loweredEq]
  exact readEq _ _

theorem catalogueEq (ok : A.arity ≤ m)
    (h : eval (two m A.code) x = program (BookCode.address A ok)) :
    eval (two m A.code) (catalogue x) = ctxCode (Funded.model A ok).catalogue := by
  rw [catalogue,TupleCode.binaryEval,TupleCode.binaryEval,requestsEq ok h,
    Traversal.zero,rootsEq,Pattern.numeralEval]
  exact Lists.eval_append _ _ _

/-- The same transfer program produces both the root symbol and the
ordered list of requests used by the gate. -/
theorem gateSymbols : ∃ s : Nat → Term 2, ∀ k m (A : Signed.Formula) (ok : A.arity ≤ m),
    eval (two m A.code) (s k) = program (legacyGate (Funded.model A ok) k) := by
  obtain ⟨u,r⟩ := Uniform.readProgram
  obtain ⟨f,h⟩ := GateCode.compile
  refine ⟨fun k => GateCode.wrap k (.binary f (catalogue (OpenCode.assemble u)) .zero),?_⟩
  intro k m A ok
  apply GateCode.wrapEq
  rw [TupleCode.binaryEval,catalogueEq ok (OpenCode.addressEq ok (r m A ok)),Traversal.zero]
  exact h _

end TimeTravelZF.Arithmetic.Certificate.Catalogue