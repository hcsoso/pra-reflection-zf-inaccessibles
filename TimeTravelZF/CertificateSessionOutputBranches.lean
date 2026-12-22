import TimeTravelZF.CertificateSessionOutputPages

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


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks

/-- The replay arguments below are indexed by the actual output of the
    machine. The time and the two membership obligations are discharged
    by the compiler for every one of the four cases. -/
structure ReturnRows (slot : Slot 2) (D : Session) (d : Case)
    (a table t : Term n) (Γ : List (Formula n)) where
  loaded : Procedure slot Γ (pages D a table (outputAt D d a t))
  grade : Procedure slot Γ (Internal.lower
    (now D.k D.policy (packed D.fuel D.k a) (outputAt D d a t).time).grade .one)
  request : Procedure slot Γ (.eq (D.qAt a (outputAt D d a t).time)
    (message (snd (snd (snd (clauses t)))) (outputAt D d a t)))

def ReturnCase (slot : Slot 2) (D : Session) (d : Case) (a table t : Term n) :=
  ∀ {Γ : List (Formula n)}, Procedure slot Γ (D.active a table t) →
    Procedure slot Γ (Service.dispatch D.test t) → Procedure slot Γ (modeAt d.mode t) →
    ReturnRows slot D d a table t Γ

def specialArm (room : Guarded.Return.Room D.k slot) {d : Case}
    (h : ReturnCase slot D d a table t) :
    Arm slot D d.mode (machine d D.k D.fuel D.policy) a table t := by
  intro Γ old call tag
  let u := h old call tag
  exact directAdvance room d u.loaded u.grade u.request

def actions (D : Session) (regular minimum left right collect : Program 2) : Actions :=
  let f := fun d => machine d D.k D.fuel D.policy
  ⟨f .roof, f .collection, f .graph, f .counter, regular, minimum, left, right, collect⟩

def outputBranches (room : Guarded.Return.Room D.k slot)
    (special : ∀ d, ReturnCase slot D d a table t)
    {regular minimum left right collect : Program 2}
    (one : OrdinaryArm slot D 1 regular a table t)
    (two₀ : OrdinaryArm slot D 2 minimum a table t)
    (three : OrdinaryArm slot D 3 left a table t)
    (four : OrdinaryArm slot D 4 right a table t)
    (five : OrdinaryArm slot D 5 collect a table t) :
    Branches slot D (actions D regular minimum left right collect) a table t :=
  ⟨specialArm room (special .roof), specialArm room (special .collection),
    specialArm room (special .graph), specialArm room (special .counter),
    one,two₀,three,four,five⟩

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded