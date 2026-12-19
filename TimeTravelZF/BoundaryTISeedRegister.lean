import TimeTravelZF.BoundaryTIProvenanceMaximal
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

def recordsAt (M : Funded.Model) (scanner pol : Program 3) (k : Nat)
    (a tape log shelf : Term n) :=
  let g := M.input k a
  let src := Batch.Mixed.now k pol g .zero
  TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal.filed M k scanner a (header g).budget (compiledTable (M.program k) a)
    src.log (Labels.initial k pol g) tape log shelf

def appendService (M : Funded.Model) (scanner pol : Program 3) (j i : Nat)
    (r : Request) (a tape log shelf : Term n)
    (old : Proof Δ (recordsAt M scanner pol (j+1) a tape log shelf)) :
    Proof Δ (recordsAt M scanner pol (j+1) a tape
      (Journal.put j i r (M.input (j+1) a) log) (snoc shelf .zero)) := by
  have data := seedPair (Δ := Δ) M (j+1) pol a
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact addRecord M r.large _ _ (Journal.slotFrame j i) (ClosedUse.form r.body) link.past clock old

def registerAll (M : Funded.Model) (scanner pol : Program 3) (j h : Nat) (a tape : Term n) :
    Proof Δ (recordsAt M scanner pol (j+1) a tape
      (Journal.book j (M.input (j+1) a) h) (Journal.cells h)) := by
  match h with
  | 0 => exact noRecords M _ _ _ _ _ _ _ _
  | i+1 =>
    have step : Proof Δ _ := registerAll M scanner pol j i a tape
    exact appendService M scanner pol j i .collection a tape _ _
      (appendService M scanner pol j i .roofs a tape _ _ step)
termination_by structural h

def registerBase (M : Funded.Model) (scanner pol : Program 3) (k : Nat) (a tape : Term n) :
    let B := initialBase M a k
    Proof Δ (recordsAt M scanner pol k a tape B.log B.shelf) := by
  cases k with
  | zero => exact noRecords M _ _ _ _ _ _ _ _
  | succ j =>
    let g := M.input (j+1) a
    change Proof Δ (recordsAt M scanner pol (j+1) a tape
      (Loaded.read g (Journal.plan j).log) (Loaded.read g (Journal.cells (j+1))))
    rw [Journal.logEq,Journal.readCells]
    exact registerAll _ _ _ _ _ _ _

def registerRoot (M : Funded.Model) (scanner pol : Program 3) (k : Nat) (a tape f : Term n) :
    let B := (initialBase M a k).append k (M.input k a) f
    Proof Δ (recordsAt M scanner pol k a tape B.log B.shelf) :=
  fileRecord M (seedPair M k pol a) (registerBase M scanner pol k a tape) f

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
