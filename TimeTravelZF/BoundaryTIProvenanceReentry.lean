import TimeTravelZF.BoundaryTIProvenanceOpen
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

def selected (c : Term n) (i : Nat) :=
  Formula.eq (key (address c)) (.numeral (10+(i+1)))

/-- The incoming archive belongs to the argument. Its certificate is
independent of the pointer certificate used to locate the receiver. -/
def reenter {a b : Term n}
    (old : Proof Δ (intact test T G.log))
    (call : Proof Δ (Tower.destination G u f x c))
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f a b))
    (deep : Proof Δ (Deep.ok b))
    (legacy : Proof (prior test (address c) :: Δ) R)
    (run : ∀ i A, Occurs T i A →
      Proof (offered T G u f a b i A ::
        ((selected c i :: Δ).map Formula.weaken).map Formula.weaken) R.weaken.weaken) :
    Proof Δ R := by
  refine returnTo old call legacy ?_
  intro i A pos
  let E := Formula.conj (selected c i) (claim A (address c))
  have savedRow : Proof (E :: linked u f (address c) :: Δ) E := .logical (.premise .zero)
  have data : Proof (E :: linked u f (address c) :: Δ) (inputAt G u f a b (address c)) :=
    .conjIntro (PRA.under _ (PRA.under _ tree))
      (.conjIntro (PRA.under _ (PRA.under _ deep)) (.logical (.premise (.succ .zero))))
  refine .impElim (.impIntro ?_) (.conjLeft savedRow)
  refine useSaved pos (PRA.under _ data) (PRA.under _ (.conjRight savedRow)) ?_
  exact PRA.embed (run i A pos) (.keep _ (.keep _ (.skip _ (.skip _ (.ident _)))))

end TimeTravelZF.Inaccessible.Induction.Provenance
