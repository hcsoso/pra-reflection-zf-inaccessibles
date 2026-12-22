import TimeTravelZF.CertificateSessionWaitingCommands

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Prepare (router)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule (selectCode)
open Travel.Agreement.ProofTree (Reframe.values)
variable {k : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry (itemLaw itemProof itemSub itemOutput)
open TreeScan.Travel.Agreement.ProofTree (Move.proofAt)

open Launch.BankSeed.Numerals

/-- Travel depends only on the first output. A waiting call has the
    same ticket and a different queue entry from a returning call. -/
def waitTravel (room : Room D.k slot)
    (bound : Slot.formulaPeak (Landing.law D.k Term.var) < slot.arity)
    (old : Procedure slot Δ (D.active a table t))
    (cmd : Procedure slot Δ (D.waitingCommands a t)) :
    Procedure slot Δ (D.nextRow a t) := by
  let g := packed D.fuel D.k a
  let i := clock t
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let σ : Fin 5 → Term n := Fin.cases g (Fin.cases v (triple s table t))
  have gt := room.wide
  have src : Procedure slot Δ (Landing.source D.k g v table t) :=
    join gt old.conjLeft.conjLeft.conjRight.conjLeft
      (join gt old.conjRight.conjRight.conjRight.conjLeft old.conjRight.conjRight.conjLeft)
  have rule := (Landing.instanceAt (Δ := Δ) bound σ).impElim src
  have act := cmd.conjLeft
  have ok := issueGuard gt (guardRewrite gt act rule.conjLeft)
  have passed := Entries.append gt old.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft ok
  have inv := inductionSafe (Δ := Δ) room D.policy (.unary (packedCost D.fuel) a) a (.unary .succ i)
  have step := Procedure.chainEq gt (.small gt (stepRegister D.k D.policy g i))
    (.mapThree gt (Batch.Mixed.machine D.k) (.small gt (.refl _)) (.small gt (.refl _)) act)
  exact join gt passed (join gt (inv.impElim passed) (rule.conjRight.impElim step))

def waitLabels (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (TagRun.sameLaw D.k Term.var) < slot.arity)
    (old : Procedure slot Δ (D.active a table t))
    (cmd : Procedure slot Δ (D.waitingCommands a t))
    (row : Procedure slot Δ (D.nextRow a t)) :
    Procedure slot Δ (D.nextLabels a t) := by
  let g := packed D.fuel D.k a
  let i := clock t
  let emit := tickets D.k (runAt D.k D.send)
  let decide := updatesAt (replyAt D.k D.reply)
  have page := row.conjRight.conjRight.conjLeft
  have eq := TagRun.stay (init := D.init) (emit := emit) (decide := decide)
    (g := g) (idx := i) (x := t) gt bound cmd.conjLeft page
  have sync := old.conjLeft.conjLeft.conjLeft.conjLeft.conjRight
  exact join gt (.chainEq gt eq sync.conjLeft)
    (.chainEq gt sync.conjRight.conjLeft (.symm gt (.unary gt Lists.size page)))

def waitingReturn (D : Session) (a table t : Term n) :=
  Formula.conj (D.active a table t) (.conj (D.nextRow a t) (D.waitingQueue a t))

def waitTrip (room : TripRoom D.k slot)
    (old : Procedure slot Δ (D.active a table t))
    (yes : Procedure slot Δ (Service.dispatch D.test t)) :
    Procedure slot Δ (.conj (D.waitingReturn a table t) (D.nextLabels a t)) := by
  let gt := room.wide
  have cmd := dispatchCommands (D := D) (a := a) (table := table) (t := t) room.toLoadRoom old yes
  have row := waitTravel (D := D) (a := a) (table := table) (t := t) room.toRoom room.travel old cmd
  have labels := waitLabels (D := D) (a := a) (table := table) (t := t) gt room.labels old cmd row
  exact join gt (join gt old (join gt row cmd.conjRight)) labels

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
