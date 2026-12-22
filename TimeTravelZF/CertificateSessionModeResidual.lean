import TimeTravelZF.CertificateSessionDispatchAll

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped waitingAt)

/-- After the first four tests fail we have exactly the exclusion
    required by the old service deduction. -/
def skippedAt (gt : 3 < slot.arity) (D : Session) (a table t : Term n) :
    Procedure slot (after9 D a table t) (skipped t) :=
  join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (join gt (.logical (.premise (.succ (.succ .zero)))) (join gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def remainingAt (gt : 3 < slot.arity) (D : Session) (a table t : Term n) :
    Procedure slot (after2 D a table t) (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Joint.remaining t) :=
  join gt (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero)))))))
    (join gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

def lastInput (gt : 3 < slot.arity) (D : Session) (a table t : Term n) :
    Procedure slot (after4 D a table t)
      (.conj (D.active a table t) (.conj (waitingAt t) (TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Joint.remaining t))) := by
  have service : Procedure slot (after4 D a table t) (Service.dispatch D.test t) :=
    .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  exact join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) (join gt service.conjLeft
    (join gt (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero)))))))

def fifth (D : Session) (a table t : Term n)
    (support : Procedure slot (after4 D a table t)
      (.imp (modeAt 3 t).neg (.imp (modeAt 4 t).neg (modeAt 5 t)))) :
    Procedure slot (after4 D a table t) (modeAt 5 t) :=
  (support.impElim (.logical (.premise (.succ .zero)))).impElim (.logical (.premise .zero))

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded