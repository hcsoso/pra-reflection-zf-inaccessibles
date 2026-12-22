import TimeTravelZF.CertificateSessionFifthLive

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

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Joint renaming remaining → lowCases
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (waitingAt)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
variable {raw : Program 1}


/-- The four special modes consume a positive test. Ordinary modes can
    additionally rely on the failure of all four special tests. -/
def Arm (slot : Slot 2) (D : Session) (d : Nat) (cmd : Program 2) (a table t : Term n) :=
  ∀ {Γ : List (Formula n)}, Procedure slot Γ (D.active a table t) →
    Procedure slot Γ (Service.dispatch D.test t) → Procedure slot Γ (modeAt d t) →
    Procedure slot Γ (advances D a table t (.binary cmd a t))

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)

def OrdinaryArm (slot : Slot 2) (D : Session) (d : Nat) (cmd : Program 2) (a table t : Term n) :=
  ∀ {Γ : List (Formula n)}, Procedure slot Γ (D.active a table t) →
    Procedure slot Γ (Service.dispatch D.test t) → Procedure slot Γ (skipped t) →
    Procedure slot Γ (modeAt d t) → Procedure slot Γ (advances D a table t (.binary cmd a t))

structure Branches (slot : Slot 2) (D : Session) (r : Actions) (a table t : Term n) where
  roof : Arm slot D 6 r.roof a table t
  collection : Arm slot D 7 r.collection a table t
  graph : Arm slot D 8 r.graph a table t
  counter : Arm slot D 9 r.counter a table t
  regular : OrdinaryArm slot D 1 r.regular a table t
  minimum : OrdinaryArm slot D 2 r.minimum a table t
  left : OrdinaryArm slot D 3 r.left a table t
  right : OrdinaryArm slot D 4 r.right a table t
  collect : OrdinaryArm slot D 5 r.collect a table t

def combine (gt : 3 < slot.arity)
    (bound : Slot.formulaPeak (FifthMode.law D.k Term.var) < slot.arity)
    (testEq : D.test = Mode.Screen.ordinary D.k raw) {r : Actions}
    (h : Branches slot D r a table t) : Cases slot D r a table t where
  roof := h.roof
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))
  collection := h.collection
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise .zero))
  graph := h.graph
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise .zero))
  counter := h.counter
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise .zero))
  regular := h.regular
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (join gt (.logical (.premise (.succ (.succ (.succ .zero)))))
        (join gt (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))))
    (.logical (.premise .zero))
  minimum := h.minimum
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
        (join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero)))))))
    (.logical (.premise .zero))
  left := h.left
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (.logical (.premise (.succ (.succ (.succ .zero))))))))
    (.logical (.premise .zero))
  right := h.right
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise .zero))
  collect := h.collect
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
        (join gt (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))))
    (collectMode gt bound testEq a table t)

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded