import TimeTravelZF.CertificateSessionClock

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

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
def policy (D : Session) :=
  runningPolicy D.k D.init (tickets D.k (runAt D.k D.send)) (updatesAt (replyAt D.k D.reply))

def missed (D : Session) (a j : Term n) :=
  (Inputs.passes (blockCheck D.k D.policy) j (packed D.fuel D.k a)).neg

def segment (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (j : Term n)
    (initial : Procedure slot Δ (D.active a table t)) :
    let u := D.loop a t j
    let pass := Inputs.passes (blockCheck D.k D.policy) j
      (packed D.fuel D.k a)
    Procedure slot Δ (.conj (D.active a table u)
      (.imp pass.neg (dispatch D.test u).neg)) := by
  let u := D.loop a t j
  let q := blockCheck D.k D.policy
  let x := packed D.fuel D.k a
  have run := (iterateCalls (Δ := Δ) room step a table t j).impElim initial
  have last := run.conjLeft
  have accepted : Procedure slot Δ (Inputs.passes q (clock u) x) :=
    last.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  exact join room.wide last (((stopLaw room.wide q x (clock u) j (dispatch D.test u)).impElim
    accepted).impElim run.conjRight)


def called (D : Session) (t : Term n) := prior D.test (Frozen.callAddress t)

def numerical (D : Session) (a table t j : Term n) :=
  let z := D.loop a t j
  Formula.conj (D.active a table z) (D.called z).neg

def returning (D : Session) (a table t j : Term n) :=
  let z := D.loop a t j
  Formula.conj (D.active a table z) (.conj (D.called z)
    (.conj (awaiting z).neg (Internal.lower (clock z) (clock t))))

def respond (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (initial : Procedure slot Δ (D.active a table t))
    (miss : Procedure slot Δ (D.missed a j))
    (excluded : Procedure slot Δ (D.numerical a table t j).neg) :
    Procedure slot Δ (D.returning a table t j) := by
  have run := segment room step j initial
  have stop := run.conjRight.impElim miss
  have bound := ((clockBound (Δ := Δ) room step a table t j).impElim initial).conjRight
  let z := D.loop a t j
  have call := Service.forceCall (B := D.called z) room.wide run.conjLeft excluded
  refine join room.wide run.conjLeft (join room.wide call (join room.wide ?_ bound))
  refine .impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) stop) call
  exact .impElim (.logical (.premise (.succ (.succ .zero))))
    (join room.wide (.logical (.premise .zero)) (.logical (.premise (.succ .zero))))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
