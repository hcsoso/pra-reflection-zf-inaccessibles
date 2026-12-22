import TimeTravelZF.CertificateSessionFixedServices
import TimeTravelZF.CertificateSessionServiceCapacity
import TimeTravelZF.CertificateSessionHistoryStartRouted
import TimeTravelZF.CertificateSessionMinimumHistory
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open CommandProof (FixedBranches)
variable {n : Nat} {D : Session} {slot : Slot 2} {raw admission : Program 1}
variable {a table t : Term n} {minimum : Program 2}

def fixedAtWidth (h : serviceWidth D.k ≤ slot.arity)
    (gate : D.site = Mode.Screen.site D.k raw admission)
    (channel : PriceFloor.Channel slot D)
    (P rest back : Program 3)
    (send : D.send = controllerSend D.k P rest)
    (reply : D.reply = controllerReply D.k P back) :
    FixedBranches slot D (D.services minimum D.fifthMachine) a table t :=
  branchesAtWidth h gate (controllerTables (D := D) P rest back send reply) channel rfl rfl

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
