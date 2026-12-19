import TimeTravelZF.BoundaryTIProvenanceLeaves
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

def gather (pos : Occurs T i A) (run : Leaves (n := n+2)
    ((Δ.map Formula.weaken).map Formula.weaken) T (raised (raised G)) R.weaken.weaken) :
    Proof (offered T G u f x c i A :: (Δ.map Formula.weaken).map Formula.weaken)
      R.weaken.weaken := by
  have len (j : Nat) (v : Term (n+2)) : (vector j v).length = j := by
    induction j generalizing v <;> simp [vector, *]
  have law := reduceOffer (u := twice u) (f := twice f) (x := twice x) (c := twice c)
    (w := .var 1) (xs := vector A.arity (.var 0)) A pos (by rw [len]; exact Nat.le_refl _) run
  exact .impElim (.impElim (PRA.under _ law) (.conjLeft (.logical (.premise .zero))))
    (.conjRight (.logical (.premise .zero)))

def callbacks {a b : Term n}
    (old : Proof Δ (intact test T G.log))
    (call : Proof Δ (Tower.destination G u f x c))
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f a b))
    (deep : Proof Δ (Deep.ok b))
    (legacy : Proof (prior test (address c) :: Δ) R)
    (run : Leaves ((Δ.map Formula.weaken).map Formula.weaken)
      T (raised (raised G)) R.weaken.weaken) : Proof Δ R := by
  refine reenter old call tree deep legacy ?_
  intro i A pos
  exact PRA.embed (gather (Δ := Δ) (R := R) (u := u) (f := f) (x := a) (c := b)
    (G := G) pos run) (.keep _ (.skip _ (.ident _)))

end TimeTravelZF.Inaccessible.Induction.Provenance
