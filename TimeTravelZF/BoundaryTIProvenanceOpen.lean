import TimeTravelZF.BoundaryTIProvenanceLift
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}

def twice (a : Term n) := rise (rise a)

def offered (T : Signed.Formula) (G : Tower.Site n) (u f x c : Term n)
    (i : Nat) (A : Signed.Formula) :=
  Formula.conj (slots (.var 1) (vector A.arity (.var 0)) A.arity)
    (Tower.offer T (raised (raised G)) .zero (twice u) (twice f) (twice x) (twice c)
    (.var 1) Signed.Term.var (vector A.arity (.var 0)) i A)

/-- The two bound variables are fresh. The continuation need only
handle the reply built from the very tuple recovered at the saved row. -/
def useSaved (pos : Occurs T i A) (base : Proof Δ (inputAt G u f x c z))
    (h : Proof Δ (claim A z))
    (run : Proof (offered T G u f x c i A :: (Δ.map Formula.weaken).map Formula.weaken)
      R.weaken.weaken) : Proof Δ R := by
  refine .impElim (.impIntro ?_) base
  refine unpack (PRA.under _ h) ?_
  have data : Proof (evidence A (twice z) (.var 1) (.var 0) ::
      ((inputAt G u f x c z :: Δ).map Formula.weaken).map Formula.weaken)
      (inputAt G u f x c z).weaken.weaken := .logical (.premise (.succ .zero))
  rw [liftInput,liftInput] at data
  have info := Proof.conjRight (Proof.conjRight data)
  have reply := resumeAt (G := raised (raised G)) pos (.conjLeft data)
    (.conjLeft (.conjRight data)) (.conjLeft info) (.conjRight info)
    (.logical (.premise .zero))
  exact .impElim (PRA.under _ (PRA.under _ (.impIntro run)))
    (.conjIntro (.conjLeft (.conjRight (.conjRight (.logical (.premise .zero))))) reply)

end TimeTravelZF.Inaccessible.Induction.Provenance
