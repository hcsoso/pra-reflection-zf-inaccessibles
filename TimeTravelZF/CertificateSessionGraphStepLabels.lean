import TimeTravelZF.CertificateSessionGraphStep

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

/-- The second pair starts with the two labels appended by the first pair. -/
def graphLastLabels (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (TagRun.indexedDouble D.k Term.var) < slot.arity)
    (record : Procedure slot Δ (D.graphRecord a table t))
    (cmd : Procedure slot Δ (D.graphStep a t))
    (step : let g := packed D.fuel D.k a
            let i := Term.unary .succ (.unary .succ (clock t))
            let v := reg D.k D.policy g
            Procedure slot Δ (IndexedPair.result D.k g (v i) (v (.unary .succ i)) .zero)) :
    Procedure slot Δ (D.paddedAt a (.unary .succ (.unary .succ (clock t)))
      (padLabels (snd (papers t)) 2)) := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (.unary .succ (clock t))
  let labels := padLabels (snd (papers t)) 2
  let emit := tickets D.k (runAt D.k D.send)
  let decide := updatesAt (replyAt D.k D.reply)
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let z := instruction D.k D.policy g i
  let l := tagTape D.k D.init emit decide g i
  let pick := TagRun.picked D.k D.init emit decide g i
  let σ : Fin 8 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases z (Fin.cases l (triple pick labels .zero)))))
  have sync := record.conjRight.conjRight.conjRight.conjRight.conjLeft
  have rule := (TagRun.indexedDoubleAt (Δ := Δ) bound σ).impElim cmd.conjLeft
  have result := ((rule.impElim step.conjLeft).impElim sync.conjLeft).impElim sync.conjRight.conjLeft
  exact join gt (.chainEq gt (.small gt (TagRun.advanceTags D.k D.init emit decide g i))
    result.conjLeft) result.conjRight

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
