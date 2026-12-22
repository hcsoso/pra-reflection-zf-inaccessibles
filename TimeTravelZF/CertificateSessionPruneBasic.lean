import TimeTravelZF.CertificateSessionPrune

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
set_option maxHeartbeats 520000
set_option pp.maxSteps 300

namespace Session
variable {D : Session}



open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt restriction)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TreeScan.Separate
variable {raw admission : Program 1}

open Script.Scan
namespace Prune
variable {q left right : Program 3} {x g h l f : Term n}

open Inaccessible.Induction.Transfer

def advance (room : BookRead.Room slot) (r : Program 3)
    (off : Procedure slot Δ (D.unavailable u))
    (hit : Procedure slot Δ (ruleAt (Reader.basic r) D.scanner u)) :
    Procedure slot Δ (ruleAt r D.scanner u) := by
  have neg := off.conjLeft.conjRight.conjRight
  have noKeep := (BookRead.excludeAt room .zero .zero off).conjLeft
  exact peel room.wide noKeep (peel room.wide neg.conjLeft (peel room.wide neg.conjRight hit))

def skipCut (gt : 3 < slot.arity) (r : Program 3)
    (off : Procedure slot Δ (D.unavailable u))
    (hit : Procedure slot Δ (ruleAt (eitherP cutRule r) D.scanner u)) :
    Procedure slot Δ (ruleAt r D.scanner u) :=
  peel gt off.conjLeft.conjRight.conjLeft hit

def skipSets (gt : 3 < slot.arity) (r : Program 3)
    (off : Procedure slot Δ (D.unavailable u))
    (hit : Procedure slot Δ (ruleAt (eitherP Replace.rule (eitherP SetKeys.insertRule r)) D.scanner u)) :
    Procedure slot Δ (ruleAt r D.scanner u) :=
  peel gt off.conjRight.conjLeft (peel gt off.conjRight.conjRight hit)

end Prune
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
