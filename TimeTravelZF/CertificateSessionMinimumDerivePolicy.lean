import TimeTravelZF.CertificateSessionMinimumDerive
import TimeTravelZF.CertificateDynamicBoot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runSharedAt, update → replyAt
variable {n : Nat} {u v : Slot 2 → Program 3} {q : Slot 2 → Program 1}
variable {x i : Slot 2 → Term n}

def policy (k : Nat) (hq : Head q) (hu : Head u) (hv : Head v) :
    Head (fun S => runningPolicy k (q S) (tickets k (runSharedAt k (u S))) (updatesAt (replyAt k (v S)))) := by
  derive_shared

def instruct (k : Nat) (hu : Head u) (hx : Item x) (hi : Item i) :
    Item (fun S => instruction k (u S) (x S) (i S)) := by
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared