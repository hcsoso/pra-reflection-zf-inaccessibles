import TimeTravelZF.BoundaryTIProvenanceCargoLift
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {M : Transfer.Funded.Model} {scanner : Program 3} {input labels tape shelf : Term n}
def Retain (Δ : List (Formula n)) (M : Transfer.Funded.Model) (scanner : Program 3)
    (input : Term n) (test : Program 1) (T : Signed.Formula) (k : Nat)
    (cfg : Header n) (tab prev : Term n) (R : Formula n) :=
  ∀ (s : State (n+3)) (tags cells stack : Term (n+3)),
    Proof (Formula.conj (later test T k (upHeader cfg) (up tab) (up prev) s)
      (carriedAt M scanner (up input) k (upHeader cfg) s.current (up tab)
        tags cells s.log stack) :: upCtx Δ) R.weaken.weaken.weaken

def provisionAt (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (k : Nat) (cfg : Header n) (src : Row n) (tab g c labels tape shelf : Term n) :=
  provision M scanner input k cfg (nextRow k cfg src c) tab (padLabels labels 2)
    (padLabels tape 2) g shelf (afterPair k cfg src c)

def closeCargo (labels tape shelf : Term n)
    (run : Retain Δ M scanner input test T k cfg tab src.tape R) :
    Next (provisionAt M scanner input k cfg src tab g c labels tape shelf :: Δ)
      test T k cfg src tab g c (padLabels labels 2) R := by
  intro j B m d v ys pos scope
  let tags := padLabels labels 2
  let cells := padLabels tape 2
  let F := provisionAt M scanner input k cfg src tab g c labels tape shelf
  let dst := nextRow k cfg src c
  let G := siteAt k cfg.budget tab dst.log dst.board g
  let D := afterPair k cfg src c
  let P := active k cfg dst src.tape
  let Q := paidReply test T (raised (raised G)) (nextPair (nextPair D))
    (twice g) (twice tags) m d (numerical v) ys j B
  let E := backed test T (raised (raised (raised G))) (nextPair (nextPair (nextPair D)))
    (up g) (up tags) (rise m) (rise d) (rise (numerical v)) (.var 0) (ys.map rise) j B
  let Ξ := E :: (Q :: ((P :: F :: Δ).map Formula.weaken).map Formula.weaken).map Formula.weaken
  refine .exElim (A := E) (.logical (.premise .zero)) ?_
  have live : Proof Ξ P.weaken.weaken.weaken := .logical (.premise (.succ (.succ .zero)))
  have ok : Proof Ξ E := .logical (.premise .zero)
  unfold P at live
  rw [liftActive,liftActive,liftActive] at live
  unfold E G at ok
  rw [liftSiteAt,liftSiteAt,liftSiteAt] at ok
  let s := resumeState k (upHeader cfg) (upRow dst) (up tab) (up g)
    (nextPair (nextPair (nextPair D))) (rise m) (rise d) (rise (numerical v)) (.var 0) j B
  have res : Proof Ξ (later test T k (upHeader cfg) (up tab) (up src.tape) s) :=
    resumeValid (cfg := upHeader cfg) (src := upRow dst) (tab := up tab)
      (prev := up src.tape) live ok
  have funded : Proof Ξ F.weaken.weaken.weaken := .logical (.premise (.succ (.succ (.succ .zero))))
  unfold F provisionAt at funded
  rw [liftProvision,liftProvision,liftProvision] at funded
  have saved := Proof.conjLeft funded
  have extended := cargoReply (siteAt k (up cfg.budget) (up tab) (up dst.log) (up dst.board) (up g))
    (nextPair (nextPair (nextPair D))) j (rise (numerical v)) (.var 0) B
    (Proof.conjRight funded) (log := up g) (Proof.conjRight saved)
  have step := run s (up tags) (up cells) (extendShelf (up shelf) B)
  exact .impElim (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (.impIntro step)))))
    (.conjIntro res (.conjIntro (.conjLeft saved) extended))

end TimeTravelZF.Inaccessible.Induction.Provenance
