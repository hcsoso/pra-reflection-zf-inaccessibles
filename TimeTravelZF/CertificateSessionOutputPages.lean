import TimeTravelZF.CertificateSessionWriteOutput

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


namespace CommandProof

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (Case Output)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.DynamicOutput (successor machine evaluate compute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (two)


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks

def pages (D : Session) (a table : Term n) (r : Output n) :=
  loadedAt D.fuel D.site D.k D.init (runAt D.k D.send) (replyAt D.k D.reply) D.scanner
    a r.time table r.journal r.labels r.tape r.frame r.shelf
    (two r.target (Exit.neg r.target)) r.values r.proofs

def message (origin : Term n) (r : Output n) :=
  requestWord (two r.target (Exit.neg r.target)) r.proofs r.target r.journal r.shelf origin

/-- A direct return places the positive formula first. The state predicate
    demands negative membership first, so the two projections are reversed. -/
def directOutput (room : Guarded.Return.Room D.k slot)
    {r : Output n} {origin : Term n}
    (data : Procedure slot Δ (pages D a table r))
    (grade : Procedure slot Δ (Internal.lower (now D.k D.policy (packed D.fuel D.k a) r.time).grade .one))
    (queued : Procedure slot Δ (.eq (D.qAt a r.time) (message origin r))) :
    Procedure slot Δ (updated D a table origin r) := by
  have gt := room.wide
  have pair := (Guarded.Return.members (Δ := Δ) room.memberBound r.target (Exit.neg r.target) .one).impElim
    (.small gt (.refl _))
  exact join gt data.conjLeft (join gt data.conjRight.conjRight
    (join gt grade (join gt pair.conjRight.conjRight
      (join gt pair.conjRight.conjLeft (Guarded.Return.supply gt queued)))))

def directAdvance (room : Guarded.Return.Room D.k slot)
    (d : Case)
    (data : Procedure slot Δ (pages D a table (outputAt D d a t)))
    (grade : Procedure slot Δ (Internal.lower
      (now D.k D.policy (packed D.fuel D.k a) (outputAt D d a t).time).grade .one))
    (queued : Procedure slot Δ (.eq (D.qAt a (outputAt D d a t).time)
      (message (snd (snd (snd (clauses t)))) (outputAt D d a t)))) :
    Procedure slot Δ (advances D a table t (.binary (machine d D.k D.fuel D.policy) a t)) :=
  executeOutput room.wide room.fields d
    (directOutput (r := outputAt D d a t) room data grade queued)

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded