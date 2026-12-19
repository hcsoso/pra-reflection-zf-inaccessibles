import TimeTravelZF.BoundaryTISeedPrice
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

open Reindex (emptyFrame)
variable {scanner : Program 3} {r : Term n}

def mount (ok : T.arity ≤ ts.length)
    (saved : Proof Δ (pairAtLevel k N p b x z u l a d))
    (env : Proof Δ (Env.live x (Env.obj (field 11 emptyFrame))))
    (cost : Proof Δ (Internal.lower N (.unary .succ (required (Specialize.actual T ts)))))
    (old : Proof Δ (rows k N table p b log labels tape emptyFrame ctx xs cs)) :
    let f := Specialize.actual T ts
    let e := entryAt 11 k N x z u l a d log emptyFrame f
    let next := logged 11 k N x z u a d log emptyFrame f
    Proof Δ (rows k N table p b next labels tape emptyFrame
      (TreeScan.push (Specialize.denial T ts) ctx) (TreeScan.push e.value xs) (TreeScan.push e.cert cs)) := by
  have ticket := issue (m₀ := 10) (log := log) (labels := labels) (tape := tape)
    (table := table) (by decide) saved env (fieldWidth ok) cost
  exact insert (extend _ old) ticket

def file (saved : Proof Δ (pairAtLevel k N p b x z u l a d))
    (old : Proof Δ (Journal.filed k scanner r N table p labels tape log shelf)) (f : Term n) :
    Proof Δ (Journal.filed k scanner r N table p labels tape
      (logged 11 k N x z u a d log emptyFrame f) (snoc shelf .zero)) := by
  have link := ChoiceBatch.unpack (Proof.conjLeft saved)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight saved)))
  exact Journal.add (j₀ := 10) (by decide) x z emptyFrame f link.past clock old

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
