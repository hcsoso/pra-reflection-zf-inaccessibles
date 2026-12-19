import TimeTravelZF.BoundaryTISeedCargoDraw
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

variable {G : Tower.Site n}

def replyReserves {log : Term n} (G : Tower.Site n) (D : Tower.PairData n)
    (i : Nat) (w z : Term n) (A : Signed.Formula)
    (old : Proof Δ (fundedPages G.level labels tape G.budget G.pages G.table log)) :
    Proof Δ (fundedPages G.level labels tape G.budget G.pages G.table
      (Tower.write G D log w Signed.Term.var z i A).log) := by
  match A with
  | .atom _ => exact old
  | .neg B =>
    let r := Tower.fresh G D log w (quoted Signed.Term.var B) (i+3)
    exact SetBirth.extend (Links.target r.note r.ref) old
  | .conj B C =>
    have first := replyReserves G D (i+2) w (fst z) B old
    exact replyReserves G D (i+2+(TimeTravelZF.Inaccessible.Induction.Answers.table B).length)
      w (snd z) C first
  | .ex B =>
    rw [Tower.write,Matrix.underVar]
    exact replyReserves G D (i+2) (Env.extended true w (fst z)) (snd z) B old
termination_by structural A

def cargoReply (G : Tower.Site n) (D : Tower.PairData n)
    (i : Nat) (w z : Term n) (A : Signed.Formula)
    (data : Proof Δ (D.ready G))
    (old : Proof Δ (cargo M scanner a G.level G.budget G.table G.pages G.board labels tape log shelf)) :
    Proof Δ (cargo M scanner a G.level G.budget G.table G.pages G.board labels tape
      (Tower.write G D log w Signed.Term.var z i A).log (extendShelf shelf A)) :=
  .conjIntro (replyFiles M D i w z A data (.conjLeft old))
    (.conjIntro (filterReply G D i w z A (.conjLeft (.conjRight old)))
      (replyReserves G D i w z A (.conjRight (.conjRight old))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
