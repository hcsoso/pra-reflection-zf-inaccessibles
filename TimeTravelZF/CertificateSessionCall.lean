import TimeTravelZF.CertificateSessionOutput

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


def qAt (D : Session) (a i : Term n) :=
  queued D.k D.init (runAt D.k D.send) (replyAt D.k D.reply) (packed D.fuel D.k a) i

def given (D : Session) (a i q : Term n) :=
  supplied D.k D.init D.send D.reply (packed D.fuel D.k a) i q

theorem subGiven {m : Nat} (σ : Fin n → Term m) (D : Session) (a i q : Term n) :
    (D.given a i q).subst σ = D.given (a.subst σ) (i.subst σ) (q.subst σ) := by
  simp only [given,supplied,redirectOutputs,mixedAction,Formula.neg,Term.subst_ternary,
    queued,savedAt,runControl,mixedReg,snd,packedSub,Travel.pair,Formula.subst,Term.subst_binary,
    Term.subst_unary]

def changeGiven (gt : 3 < slot.arity) {i : Term n}
    (h : Procedure slot Δ (D.given a i t)) (eq : Procedure slot Δ (.eq t u)) :
    Procedure slot Δ (D.given a i u) := by
  let P := D.given (rise a) (rise i) (.var 0)
  have inst (x : Term n) : P.instantiate x = D.given a i x := by
    simp only [P,Formula.instantiate,subGiven,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  exact Procedure.changeAt gt P eq (by rw [inst]; exact h)

def call (t : Term n) := callState (fst (fst (clauses t))) (fst (snd (clauses t)))
  (fst (snd (snd (clauses t)))) (fst (papers t)) (snd (snd (localData t)))

def callEntered (gt : 3 < slot.arity) (h : Procedure slot Δ (D.active a table t))
    (nz : Procedure slot Δ (awaiting t).neg) :
    Procedure slot Δ (D.given a (clock t) (call t)) := by
  have request := h.conjRight.conjRight.conjRight.conjRight.conjRight
  exact changeGiven (D := D) (a := a) (i := clock t) gt request
    (OutputRun.positive gt nz _ (call t))

def directAt (D : Session) (a t : Term n) :=
  OutputRun.result D.k D.init (tickets D.k (runAt D.k D.send))
    (updatesAt (replyAt D.k D.reply)) (packed D.fuel D.k a) (clock t) (call t)

def callCases (room : LoadRoom D.k slot)
    (h : Procedure slot Δ (D.active a table t))
    (nz : Procedure slot Δ (awaiting t).neg) :
    Procedure slot Δ (.conj
      (.imp (.eq (D.qAt a (clock t)) (call t)) (D.directAt a t))
      (D.given a (clock t) (call t))) := by
  refine join room.wide (.impIntro ?_) (callEntered (D := D) (a := a)
    (table := table) (t := t) room.wide h nz)
  exact OutputRun.output (k := D.k) (init := D.init) (emit := tickets D.k (runAt D.k D.send))
    (decide := updatesAt (replyAt D.k D.reply)) (g := packed D.fuel D.k a) (i := clock t)
    room.wide room.fields (.logical (.premise .zero))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
