import TimeTravelZF.CertificateSessionServiceCapacityWidth

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open CommandProof (FixedBranches)
variable {n : Nat} {D : Session} {slot : Slot 2} {raw admission : Program 1}
variable {a table t : Term n} {minimum : Program 2}

/-- Width supplies every fixed branch certificate. The program equations
and the price channel remain explicit premises of the controller. -/
def branchesAtWidth (h : serviceWidth D.k ≤ slot.arity)
    (gate : D.site = Mode.Screen.site D.k raw admission) (programs : PairTables D)
    (channel : PriceFloor.Channel slot D)
    (emit : programs.ordinary 5 = Cutting.ticket D.k) (hold : programs.remaining 5 = Cross.Driver.hold) :
    FixedBranches slot D (D.services minimum D.fifthMachine) a table t := by
  have room := (serviceCapacity D.k).fits slot h
  exact serviceBranches room.special room.regular gate programs channel
    (pairLeftArm room.left gate programs) (pairRightArm room.right gate programs)
    (fifthArm room.fifth gate programs emit hold)

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
