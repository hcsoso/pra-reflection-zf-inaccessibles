import TimeTravelZF.BoundaryTISeedRegister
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

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Tower.Site NumericBridge.Tower.PairData)
open TimeTravelZF.Inaccessible.Induction.NumericBridge
variable {G : Tower.Site n} {D : Tower.PairData n} {M : Funded.Model}

def extendShelf (shelf : Term n) : Signed.Formula → Term n
  | .atom _ => shelf
  | .neg _ => snoc shelf .zero
  | .conj B C => extendShelf (extendShelf shelf B) C
  | .ex B => extendShelf shelf B

def filesAt (M : Funded.Model) (scanner : Program 3) (a : Term n) (G : Tower.Site n)
    (labels tape log shelf : Term n) :=
  TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal.filed M G.level scanner a G.budget
    G.table G.pages labels tape log shelf

/-- All new closures have empty auxiliary shelves. The two children
append in exactly the order used by the numerical journal writer. -/
def replyFiles {log shelf : Term n} (M : Funded.Model) (D : Tower.PairData n)
    (i : Nat) (w z : Term n) (A : Signed.Formula)
    (data : Proof Δ (D.ready G))
    (old : Proof Δ (filesAt M scanner a G labels tape log shelf)) :
    Proof Δ (filesAt M scanner a G labels tape
      (Tower.write G D log w Signed.Term.var z i A).log (extendShelf shelf A)) := by
  match A with
  | .atom _ => exact old
  | .neg B =>
    have link := ChoiceBatch.unpack (Proof.conjLeft data)
    have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
    exact addRecord M (j₀ := 10+(i+2)) (by omega) D.key D.mark w
      (TimeTravelZF.Inaccessible.Induction.NumericBridge.quoted Signed.Term.var B) link.past clock old
  | .conj B C =>
    have l := replyFiles M D (i+2) w (fst z) B data old
    exact replyFiles M D (i+2+(TimeTravelZF.Inaccessible.Induction.Answers.table B).length)
      w (snd z) C data l
  | .ex B =>
    rw [Tower.write,Matrix.underVar]
    exact replyFiles M D (i+2) (Env.extended true w (fst z)) (snd z) B data old
termination_by structural A

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
