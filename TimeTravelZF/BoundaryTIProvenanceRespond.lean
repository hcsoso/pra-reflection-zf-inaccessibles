import TimeTravelZF.BoundaryTIProvenanceContinue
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
variable {D : Tower.PairData n}

def respond {a b labels : Term n}
    (stock : Proof Δ (fundedPair test T G D g))
    (call : Proof Δ (Tower.destination (G.update g) u f x c))
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board g (size g) u f a b))
    (deep : Proof Δ (Deep.ok b))
    (legacy : Proof (prior test (address c) :: Δ) R)
    (run : Responses ((Δ.map Formula.weaken).map Formula.weaken) test T
      (raised (raised G)) (nextPair (nextPair D)) (twice g) (twice labels) R.weaken.weaken) :
    Proof Δ R := by
  let P := fundedPair test T G D g
  refine .impElim (.impIntro ?_) stock
  refine callbacks (G := G.update g) (test := test) (T := T)
    (PRA.under P (.conjLeft stock)) (PRA.under P call)
    (PRA.under P tree) (PRA.under P deep) (PRA.embed legacy (.keep _ (.skip _ (.ident _)))) ?_
  rw [liftSite,liftSite]
  have budget : Proof (((P :: Δ).map Formula.weaken).map Formula.weaken) P.weaken.weaken :=
    .logical (.premise .zero)
  unfold P at budget
  rw [liftPair,liftPair] at budget
  refine discharge (labels := twice labels) budget ?_
  intro j B m l v ys pos scope
  exact PRA.embed (run j B m l v ys pos scope) (.keep _ (.skip _ (.ident _)))

end TimeTravelZF.Inaccessible.Induction.Provenance
