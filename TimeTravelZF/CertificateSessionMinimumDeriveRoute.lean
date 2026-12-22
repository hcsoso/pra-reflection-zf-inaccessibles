import TimeTravelZF.CertificateSessionMinimumDerive
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRouting
import TimeTravelZF.CertificateDynamicBoot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n : Nat} {u : Slot 2 → Program 3} {q : Slot 2 → Program 1}
variable {x : Slot 2 → Term n}

def emit (k : Nat) (hu : Head u) : Head (fun S => emitSelected k (u S)) := by
  derive_shared

def update (k : Nat) (hu : Head u) : Head (fun S => updateSelected k (u S)) := by
  derive_shared

def input (k : Nat) (hq : Head q) (hx : Item x) :
    Item (fun S => packed (q S) k (x S)) := by
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared