import TimeTravelZF.BoundaryTIProvenanceFullFamily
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

namespace Full
open HistoryInduction (Family member nonempty progressive maximal more)
variable {prev : Term n}

def ordinaryAt (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat)
    (cfg : Header n) (tab t : Term n) :=
  Formula.ex (.conj (storedAt M scanner (rise input) test T k (liftHeader cfg) (rise tab) (rise t) (.var 0))
    (gate (rise input) test (liftHeader cfg) (rise tab) (rise t) (.var 0)))

def lastRow (funds : Proof Δ (room T cfg))
    (ok : Proof Δ (atTape M scanner input test T k cfg tab t))
    (stop : Proof Δ (further M scanner input test T k cfg tab t).neg) :
    Proof Δ (ordinaryAt M scanner input test T k cfg tab t) := by
  let P := room T cfg
  let Q := (further M scanner input test T k cfg tab t).neg
  let E := storedAt M scanner (rise input) test T k (liftHeader cfg) (rise tab) (rise t) (.var 0)
  let Ξ := E :: (Q :: P :: Δ).map Formula.weaken
  refine .impElim (.impElim (.impIntro (.impIntro ?_)) funds) stop
  refine .exElim (PRA.under Q (PRA.under P ok)) ?_
  have wide : Proof Ξ P.weaken := .logical (.premise (.succ (.succ .zero)))
  have no : Proof Ξ (further M scanner input test T k cfg tab t).weaken.neg :=
    .logical (.premise (.succ .zero))
  unfold P at wide
  rw [liftRoom] at wide
  rw [liftFurther] at no
  have go := Proof.impElim (Proof.impElim
    (localStep (Δ := Ξ) M scanner (rise input) test T k (liftHeader cfg) (rise tab) (rise t) (.var 0)) wide)
    (.logical (.premise .zero))
  apply openExists
  exact .conjIntro (.logical (.premise .zero))
    (.impElim (.peirce (B := .falsum)) (.impIntro (.absurd (.impElim (PRA.under _ no)
      (.impElim (PRA.under _ go) (.logical (.premise .zero)))))))

def terminal (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n)
    (tab b : Term n) :=
  let F := family M scanner input test T k cfg tab b
  Formula.ex (.conj (.conj (member (language k) F) (more (language k) F).neg)
    (ordinaryAt M scanner (rise input) test T k (liftHeader cfg) (rise tab) (.var 0)))

def lastHistory (budget : cfg.budget = Term.unary .succ b) :
    Proof Δ (.imp (room T cfg) (.imp (maximal (language k) (family M scanner input test T k cfg tab b))
      (terminal M scanner input test T k cfg tab b))) := by
  let F := family M scanner input test T k cfg tab b
  let E := Formula.conj (member (language k) F) (more (language k) F).neg
  let Ξ := E :: (maximal (language k) F :: room T cfg :: Δ).map Formula.weaken
  refine .impIntro (.impIntro (.exElim (A := E) (.logical (.premise .zero)) ?_))
  have funds : Proof Ξ (room T cfg).weaken := .logical (.premise (.succ (.succ .zero)))
  have ok : Proof Ξ E := .logical (.premise .zero)
  have no := Proof.conjRight ok
  unfold F at no
  rw [moreAt _ _ _ _ _ _ _ _ _ budget] at no
  rw [liftRoom] at funds
  apply openExists
  exact .conjIntro ok (lastRow funds (.conjRight (.conjLeft ok)) no)

end Full

end TimeTravelZF.Inaccessible.Induction.Provenance
