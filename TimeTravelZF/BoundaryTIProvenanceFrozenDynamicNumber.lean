import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicSlots
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum.NestedAnswer
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (verified)
variable {k : Nat} {table bound : Term n}

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize (formula staticLink)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (frameOf)

def dynamicNumber (params : List (Term n)) (A : F) (e : Proof Δ (.eq (lhs x) t))
    (body : Proof Δ (Nested.tree k N table p b s log bound (Env.extended true y t)
      (formula params 1 A) q a))
    (h : Proof Δ (Deep.ok a)) :
    Proof Δ (Deep.ok (node (header (tagTerm 11 (formula params 1 A)) x y z) a .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read body h))
  have code := staticLink (Δ := Δ) y params (.exN A)
  have tag := Encode.tag 11 (Encode.ident (Δ := Δ) (form A))
  have link := code.eqTrans (mapTwo (Library.Partial.Walk.run true) tag (.refl _))
  have moved := Fusion.Form.openBoth (f := formula params 1 A) t link
  have fact := Truth.change moved root
  have wit := Truth.introduce (w := frameOf y params) (A := A) e fact
  have known := Truth.ofNumber tag wit
  refine Deep.make _ _ (.conjIntro (.conjIntro (Truth.change link.symmEq (.conjLeft known))
    (.impIntro ?_)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))))
  exact PRA.under _ (Truth.moveBody code.symmEq (.refl _) wit)

end Minimum.NestedAnswer
end Ledger
end Depth
end ProofTree
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal