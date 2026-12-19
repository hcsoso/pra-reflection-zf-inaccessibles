import TimeTravelZF.BoundaryTIProvenanceShift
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

def nextPair (D : Tower.PairData n) : Tower.PairData (n+1) :=
  ⟨rise D.key,rise D.mark,rise D.page,rise D.first,rise D.second⟩

theorem liftSlots (w : Term n) (xs : List (Term n)) (d : Nat) :
    (slots w xs d).weaken = slots (rise w) (xs.map rise) d := by
  rw [Formula.weaken,← Formula.subst_var ((slots w xs d).rename _),Formula.subst_rename,
    substMatches,← Term.subst_rename,Term.subst_var]
  unfold rise
  congr 1
  apply List.map_congr_left
  intro a _
  rw [← Term.subst_rename,Term.subst_var]

theorem liftSite (G : Tower.Site n) (g : Term n) :
    raised (G.update g) = (raised G).update (rise g) := by
  simp only [raised,Tower.Site.update,Travel.size,rise,Term.rename_unary]

theorem liftRequest (G : Tower.Site n) (x c w : Term n) (xs : List (Term n)) (A : Signed.Formula) :
    (request G x c w xs A).weaken = request (raised G) (rise x) (rise c) (rise w) (xs.map rise) A := by
  have q : rise (quoted (n := n) Signed.Term.var A) = quoted Signed.Term.var A := by
    simp only [rise,NumericBridge.quoted,Encode.val,Term.rename_binary,Term.rename_zero]
  have e := liftDestination G w (quoted Signed.Term.var A) x c
  rw [q] at e
  exact congr (congrArg Formula.conj e)
    (congr (congrArg Formula.conj (liftSlots w xs A.arity)) (Witness.lifted xs A))

def resources (test : Program 1) (T : Signed.Formula) (G : Tower.Site n)
    (D : Tower.PairData n) (g w : Term n) :=
  Formula.conj (intact test T g)
    (.conj (Internal.lower G.budget (.numeral (Tower.grade T+2)))
      (.conj (D.ready G) (Env.live D.key (Env.obj w))))

set_option maxHeartbeats 1600000 in
theorem liftResources (test : Program 1) (T : Signed.Formula) (G : Tower.Site n)
    (D : Tower.PairData n) (g w : Term n) :
    (resources test T G D g w).weaken =
      resources test T (raised G) (nextPair D) (rise g) (rise w) := by
  refine congr (congrArg Formula.conj (Stored.wkValid (row test T) g)) ?_
  simp only [raised,nextPair]
  lift_formulas Internal.lower Tower.PairData.ready Env.live Env.obj rise

end TimeTravelZF.Inaccessible.Induction.Provenance
