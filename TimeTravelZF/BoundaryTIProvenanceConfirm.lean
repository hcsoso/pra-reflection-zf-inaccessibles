import TimeTravelZF.BoundaryTIProvenancePaid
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
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch
open Deduction Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (pageFuel)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (Loaded.quoteRank)
open Nested.Shelf.Store (pageOf)
open Travel.Funding (required)
variable {v q : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected (identifyPage)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Service.mode Service.large Service.Regular.clear)
open Nested.Shelf (note)
open Cert.Vault.Special.Support.Check (which)
open TreeScan.Travel.Grid
open Nested.Shelf (levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open History.Insertion (callRow recallReady)
open ProofTree.Move (proofAt)

def supplyAt (test : Program 1) (T : Signed.Formula) (G : Tower.Site n)
    (D : Tower.PairData n) (g : Term n) (d : Nat) :=
  Formula.conj (fundedPair test T G D g) (allowance test g D d)

theorem liftSupply (test : Program 1) (T : Signed.Formula) (G : Tower.Site n)
    (D : Tower.PairData n) (g : Term n) (d : Nat) :
    (supplyAt test T G D g d).weaken =
      supplyAt test T (raised G) (nextPair D) (rise g) d :=
  congr (congrArg Formula.conj (liftPair test T G D g)) (liftAllowance test g D d)

def Replies (Δ : List (Formula n)) (test : Program 1) (T : Signed.Formula)
    (G : Tower.Site n) (D : Tower.PairData n) (g labels : Term n) (R : Formula n) :=
  ∀ (j : Nat) (B : Signed.Formula) (a b v : Term n) (ys : List (Term n)),
    Occurs T j B → B.arity ≤ ys.length →
    Proof (paidReply test T G D g labels a b (numerical v) ys j B :: Δ) R

def settle {labels : Term n} (funds : Proof Δ (supplyAt test T G D g d))
    (run : Replies Δ test T G D g labels R) : Priced Δ T (G.update g) d R := by
  intro j B a b v ys pos scope limit
  refine .impElim (PRA.under _ (.impIntro (run j B a b v ys pos scope))) ?_
  exact insure limit (PRA.under _ (.conjRight funds))
    (serve labels pos scope (PRA.under _ (.conjLeft funds)) (.logical (.premise .zero)))

def confirm {labels : Term n}
    (pos : Occurs T i A)
    (funds : Proof Δ (supplyAt test T G D g (Tower.grade A)))
    (args : Proof Δ (inputAt (G.update g) u f x c z))
    (h : Proof Δ (claim A z))
    (run : Replies ((Δ.map Formula.weaken).map Formula.weaken) test T
      (raised (raised G)) (nextPair (nextPair D)) (twice g) (twice labels) R.weaken.weaken) :
    Proof Δ R := by
  let P := supplyAt test T G D g (Tower.grade A)
  refine .impElim (.impIntro ?_) funds
  refine useSaved pos (PRA.under P args) (PRA.under P h) ?_
  have bank : Proof (((P :: Δ).map Formula.weaken).map Formula.weaken) P.weaken.weaken :=
    .logical (.premise .zero)
  unfold P at bank
  rw [liftSupply,liftSupply] at bank
  have handler : Priced (((P :: Δ).map Formula.weaken).map Formula.weaken)
      T (raised (raised (G.update g))) (Tower.grade A) R.weaken.weaken := by
    rw [liftSite,liftSite]
    refine settle (labels := twice labels) bank ?_
    intro j B a b v ys q scope
    exact PRA.embed (run j B a b v ys q scope) (.keep _ (.skip _ (.ident _)))
  have len (j : Nat) (v : Term (n+2)) : (vector j v).length = j := by
    induction j generalizing v <;> simp [vector, *]
  have law := pricedOffer (u := twice u) (f := twice f) (x := twice x) (c := twice c)
    (w := .var 1) (xs := vector A.arity (.var 0)) A pos
    (by rw [len]; exact Nat.le_refl _) (Nat.le_refl _) handler
  exact .impElim (.impElim (PRA.under _ law) (.conjLeft (.logical (.premise .zero))))
    (.conjRight (.logical (.premise .zero)))

end TimeTravelZF.Inaccessible.Induction.Provenance
