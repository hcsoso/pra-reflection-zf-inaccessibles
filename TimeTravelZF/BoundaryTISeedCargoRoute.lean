import TimeTravelZF.BoundaryTISeedPhysical
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData, combined → priorGate
open Reindex (emptyFrame compiledTable)

open TimeTravelZF.Inaccessible.Induction.Provenance (intact importRows)
open Arithmetic.Stopping
variable {m : Nat}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal renaming filed → registered, add → addRecord, nil → noRecords
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming file → fileRecord
variable {scanner : Program 3}

open TimeTravelZF.Inaccessible.Induction.NumericBridge
open TimeTravelZF.Inaccessible.Induction.Provenance (siteAt)
open Travel (slot)
variable {M : Funded.Model} {P B : Term n}

open TimeTravelZF.Inaccessible.Induction.Provenance (moving targetRow nextRow afterSite)
open TimeTravelZF.Inaccessible.Induction.Provenance renaming afterPair → drawnPair
variable {cfg : Header n} {src : Row n} {g v : Term n}

def carriedAt (M : Funded.Model) (scanner : Program 3) (a : Term n) (k : Nat)
    (cfg : Header n) (src : Row n) (table labels tape log shelf : Term n) :=
  Formula.conj (physical k src.log src.board labels)
    (cargo M scanner a k cfg.budget table src.log src.board labels tape log shelf)

def carryCycle (args : Proof Δ (moving k cfg.budget table src.log src.board g u f x c v l))
    (old : Proof Δ (carriedAt M scanner a k cfg src table labels tape g shelf)) :
    Proof Δ (carriedAt M scanner a k cfg (nextRow k cfg src c) table
      (padLabels labels 2) (padLabels tape 2) g shelf) := by
  have call := Proof.conjLeft args
  have recov := Proof.conjLeft call
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight recov))
  have link := ChoiceBatch.unpack (Proof.conjLeft (Proof.conjRight page))
  have credit := extendBound (Proof.conjRight call)
    (incBound (incBound (fitOfGap (zeroAdd _))))
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have extras := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have anchor := Proof.conjRight (Proof.conjRight (Proof.conjRight extras))
  have state := Identity.travel (link.guards pos) (Proof.conjLeft anchor)
  have start := extendBound (Grid.inside link.past) (incBound (fitOfGap (zeroAdd _)))
  exact .conjIntro (physicalCycle args (.conjLeft old))
    (cargoCycle cfg src c state start (.conjRight old))

def carryReply (i : Nat) (w z : Term n) (A : Signed.Formula)
    (args : Proof Δ (moving k cfg.budget table src.log src.board g u f x c v l))
    (old : Proof Δ (carriedAt M scanner a k cfg src table labels tape g shelf))
    (data : Proof Δ ((drawnPair k cfg src c).ready (afterSite k cfg src c table g))) :
    let G := afterSite k cfg src c table g
    let D := drawnPair k cfg src c
    Proof Δ (carriedAt M scanner a k cfg (nextRow k cfg src c) table
      (padLabels labels 2) (padLabels tape 2)
      (Tower.write G D g w Signed.Term.var z i A).log (extendShelf shelf A)) := by
  have nxt := carryCycle args old
  exact .conjIntro (.conjLeft nxt) (cargoReply _ _ i w z A data (.conjRight nxt))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
