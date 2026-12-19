import TimeTravelZF.BoundaryTIProvenanceReset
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

/-- A newly delivered argument has both ingredients for the next
lookup. The address is taken from the destination, and the tree
certificate is taken from the independently constructed argument. -/
def follow {labels : Term n}
    (sent : Proof Δ (delivered test T G D g labels x c w z i A))
    (legacy : Proof (prior test (address c) :: Δ) R)
    (run : Leaves ((Δ.map Formula.weaken).map Formula.weaken) T
      (raised (raised (G.update (Tower.write G D g w Signed.Term.var z i A).log)))
      R.weaken.weaken) : Proof Δ R := by
  have prepared := Proof.conjRight sent
  have cert := Proof.conjRight prepared
  exact callbacks (G := G.update (Tower.write G D g w Signed.Term.var z i A).log) (Proof.conjLeft sent) (Proof.conjLeft prepared)
    (Proof.conjLeft cert) (.conjRight (.conjRight cert)) legacy run

def Responses (Δ : List (Formula n)) (test : Program 1) (T : Signed.Formula)
    (G : Tower.Site n) (D : Tower.PairData n) (g labels : Term n) (R : Formula n) :=
  ∀ (j : Nat) (B : Signed.Formula) (a b v : Term n) (ys : List (Term n)),
    Occurs T j B → B.arity ≤ ys.length →
    Proof (handoff test T G D g labels a b (numerical v) ys j B :: Δ) R

def discharge {labels : Term n} (stock : Proof Δ (fundedPair test T G D g))
    (run : Responses Δ test T G D g labels R) : Leaves Δ T (G.update g) R := by
  intro j B a b v ys pos scope
  refine .impElim (PRA.under _ (.impIntro (run j B a b v ys pos scope))) ?_
  exact serve labels pos scope (PRA.under _ stock) (.logical (.premise .zero))

set_option maxHeartbeats 1600000 in
theorem liftPair (test : Program 1) (T : Signed.Formula) (G : Tower.Site n)
    (D : Tower.PairData n) (g : Term n) :
    (fundedPair test T G D g).weaken =
      fundedPair test T (raised G) (nextPair D) (rise g) := by
  refine congr (congrArg Formula.conj (Stored.wkValid (row test T) g)) ?_
  simp only [raised,nextPair]
  lift_formulas Internal.lower Tower.PairData.ready rise

end TimeTravelZF.Inaccessible.Induction.Provenance
