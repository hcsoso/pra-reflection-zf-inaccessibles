import TimeTravelZF.CertificateSessionWaitingTrip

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


def originAt (t : Term n) := snd (snd (snd (clauses t)))

def waitWord (t : Term n) := waiting (call t) (originAt t)

def waitOutputs (D : Session) (send answer : Program 3) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let i := clock t
  let v := reg D.k D.policy g
  Formula.conj (.eq (instruction D.k D.policy g i) (.ternary send i (Travel.pair (v i) (waitWord t)) g))
    (.eq (D.qAt a (.unary .succ i))
      (.ternary answer (Travel.pair i (v i)) (Travel.pair (v (.unary .succ i)) (waitWord t)) g))

def waitingQueue (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let v := reg D.k D.policy g j
  Formula.eq (D.qAt a j) (taggedWord 9 (Travel.pair v (Travel.pair (call t) (originAt t))))

def waitingCommands (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g (clock t)
  Formula.conj (.eq (instruction D.k D.policy g (clock t)) (Landing.ticket D.k g v t))
    (D.waitingQueue a t)

def waitingResolve (room : LoadRoom D.k slot) (send answer : Program 3) (a t : Term n) :
    Procedure slot Δ (.imp
      (D.waitOutputs (tickets D.k (runAt D.k send)) (updatesAt (replyAt D.k answer)) a t)
      (D.waitingCommands a t)) := by
  let g := packed D.fuel D.k a
  let i := clock t
  let v := reg D.k D.policy g
  let x := Travel.pair (call t) (originAt t)
  let gt := room.wide
  refine .impIntro (join gt (.chainEq gt (.conjLeft (.logical (.premise .zero))) ?_)
    (.chainEq gt (.conjRight (.logical (.premise .zero))) ?_))
  · exact .chainEq gt (TagChoice.sendEight gt D.k send i (v i) g x)
      (TagChoice.sameTravel gt room.fields D.k i (v i) g (call t) (originAt t))
  · let u := Travel.pair i (v i)
    let w := v (.unary .succ i)
    exact .chainEq gt (TagChoice.replyEight gt D.k answer u w g x)
      (TagChoice.carryEight gt room.fields u w g x)

def waitEntered (gt : 3 < slot.arity) (h : Procedure slot Δ (D.active a table t))
    (zero : Procedure slot Δ (awaiting t)) :
    Procedure slot Δ (D.given a (clock t) (waitWord t)) := by
  have request := h.conjRight.conjRight.conjRight.conjRight.conjRight
  have select : ArithmeticRow Δ (.eq (.ternary .ifZero .zero (waitWord t) (call t)) (waitWord t)) :=
    ⟨zeroBranch _ _,fun d _ => (Slot.safeTrans d _ _).mpr ⟨trivial,trivial⟩⟩
  exact changeGiven (D := D) (a := a) (i := clock t) gt request
    (.chainEq gt (.mapThree gt .ifZero zero (.small gt (.refl _)) (.small gt (.refl _)))
      (.small gt select))

def dispatchCommands (room : LoadRoom D.k slot)
    (h : Procedure slot Δ (D.active a table t))
    (yes : Procedure slot Δ (Service.dispatch D.test t)) :
    Procedure slot Δ (D.waitingCommands a t) := by
  let gt := room.wide
  let Q := Formula.eq (D.qAt a (clock t)) (waitWord t)
  have r := waitEntered (D := D) (a := a) (table := table) (t := t) gt h yes.conjLeft
  refine Service.byCases (A := Q) gt (.impIntro ?_) ?_
  · exact (waitingResolve (D := D) room D.send D.reply a t).impElim
      (OutputRun.output (k := D.k) (init := D.init) (emit := tickets D.k (runAt D.k D.send))
        (decide := updatesAt (replyAt D.k D.reply)) (g := packed D.fuel D.k a) (i := clock t)
        gt room.fields (.logical (.premise .zero)))
  · refine .impElim (.impIntro (.impIntro ?_)) r
    exact (waitingResolve (D := D) room (.zero 3) (.zero 3) a t).impElim
      (.conjRight (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
