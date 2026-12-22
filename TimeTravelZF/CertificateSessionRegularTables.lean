import TimeTravelZF.CertificateSessionSpecialReturns
import TimeTravelZF.CertificateSessionRegularResetBase


set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
variable {p labels extra : Term n} {src : Row n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.Symbolic (journal)
variable {base aux : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (supplied)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Redirect renaming outputs → redirectOutputs
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (queued)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming reg → mixedReg, action → mixedAction
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming saved → savedAt, run → runControl
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Control (callState)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (liftCommand)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (waiting)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming mode → readMode, modeCode → modeProgram, modeEq → modeRead
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
variable {d : Nat}


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket roofEq)
open Travel.Agreement
open Travel.Agreement.ProofTree.Depth.Ledger.Facts (pt)
open Replay Replay.SetReply Replay.SetReply.Ticket

open Inputs Inputs.Archive Inputs.Archive.Links
open Travel.Agreement.Track.Batch (refAt)
variable {raw admission : Program 1}

structure RegularTables (D : Session) extends CounterTables D where
  nextSend : Program 3
  nextReply : Program 3
  reset : ordinary 1 = Service.Regular.resetAt D.k
  keep : remaining 1 = Service.Regular.retain
  sendPair : last = selectTag 16 roofTicket nextSend
  replyPair : other = selectTag 16 (Service.Regular.Refill.Output.program D.k) nextReply

open TagChoice (applySwitch)

def sendRegular (gt : 3 < slot.arity) (programs : RegularTables D) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 15 x)
    Procedure slot Δ (.eq (.ternary (tickets D.k (runAt D.k D.send)) i w g)
      (.ternary roofTicket i w g)) := by
  rw [programs.send,programs.sendTail,programs.sendLast,programs.sendPair]
  refine .chainEq gt (applySwitch (j := 15) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 5) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 6) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 3) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 9) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 10) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 20) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 19) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 15) (a := 16) gt (by decide) _ _ i v g x

def replyRegular (gt : 3 < slot.arity) (programs : RegularTables D) (i v g x : Term n) :
    let w := Travel.pair v (taggedWord 15 x)
    Procedure slot Δ (.eq (.ternary (updatesAt (replyAt D.k D.reply)) i w g)
      (.ternary (Service.Regular.Refill.Output.program D.k) i w g)) := by
  rw [programs.reply,programs.replyTail,programs.replyLast,programs.replyPair]
  refine .chainEq gt (applySwitch (j := 15) (a := 11) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 12) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 13) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 14) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 15) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 8) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 5) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 6) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 3) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 9) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 10) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 20) gt (by decide) _ _ i v g x) ?_
  refine .chainEq gt (applySwitch (j := 15) (a := 19) gt (by decide) _ _ i v g x) ?_
  exact applySwitch (j := 15) (a := 16) gt (by decide) _ _ i v g x

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
