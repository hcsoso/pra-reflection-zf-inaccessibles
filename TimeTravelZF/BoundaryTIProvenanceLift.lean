import TimeTravelZF.BoundaryTIProvenanceDestination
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot Preserve.riseSnapshot)

def raised (G : Tower.Site n) : Tower.Site (n+1) :=
  ⟨G.level,rise G.budget,rise G.table,rise G.pages,rise G.board,rise G.log,rise G.bound⟩

def inputAt (G : Tower.Site n) (u f x c z : Term n) :=
  Formula.conj (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c)
    (.conj (Deep.ok c) (linked u f z))

theorem liftInput (G : Tower.Site n) (u f x c z : Term n) :
    (inputAt G u f x c z).weaken =
      inputAt (raised G) (rise u) (rise f) (rise x) (rise c) (rise z) := by
  have aux (s : Term n) :
      (Nested.tree G.level G.budget G.table G.pages G.board s G.log G.bound u f x c).weaken =
        Nested.tree G.level (rise G.budget) (rise G.table) (rise G.pages) (rise G.board)
          (rise s) (rise G.log) (rise G.bound) (rise u) (rise f) (rise x) (rise c) := by
    simp only [Nested.tree,ProofTree.Parametric.valid,ProofTree.Parametric.value,ProofTree.config,Nested.world,
      ProofTree.child,ProofTree.stamp,Cert.header,Cert.pointer,Cert.details,node,lhs,rhs,
      hd,tl,Travel.pair,snd,Formula.weaken,Formula.rename,rise,Term.rename_binary,
      Term.rename_unary,Term.rename_one]
  have tree := aux (snapshot G.level G.pages G.board)
  rw [TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Preserve.riseSnapshot] at tree
  unfold inputAt Nested.archived
  change Formula.conj _ _ = _
  refine congr (congrArg Formula.conj tree) ?_
  simp only [linked,Deep.ok,Deep.value,compatible,Links.shape,Denials.rank,
    agreement,Partial.Walk.code,Env.nums,Nested.Shelf.Store.frameOf,sourceF,fst,snd,
    Formula.rename,rise,Term.rename_unary,Term.rename_binary,Term.rename_one,Term.rename_zero]

end TimeTravelZF.Inaccessible.Induction.Provenance
