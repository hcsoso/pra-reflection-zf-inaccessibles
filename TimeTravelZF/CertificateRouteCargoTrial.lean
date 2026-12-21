import TimeTravelZF.CertificateRouteCargoSub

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {D : Session}


open Inputs Inputs.Archive Inputs.Archive.Links
open TreeScan.Travel.Agreement ProofTree.Depth
open Track.Batch (noteAt refAt)
open Mode.Screen
open Frozen (late signs)
open Script.Scan
open Answers
open History (numberSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable {p base prev z : Term n} {raw adm : Program 1}



def cycleMap (D : Session) (p a table t : Term n) : Fin 29 → Term n :=
  let r := D.row a t
  let s := Frozen.pairState r t
  let h := History.header (startInput D.fuel D.k p)
  Full.assignAll h table r.tape p [r.log,r.board,r.key,r.marker,r.amount,r.first,r.second,
    r.domain,r.graph,r.grade,s.log,s.frame,s.body,s.payload,s.receiverTree,s.argument,
    s.argumentTree,snd (papers t),fst (localData t),snd (snd (localData t))]

def cycled (D : Session) (p a table t : Term n) :=
  (Cycle.finish D.k (Cycle.fileAt D.fuel D.scanner)).subst (D.cycleMap p a table t)

def cycleOf (gt : 3 < slot.arity) (bound : Slot.formulaPeak (Cycle.law D.k) < slot.arity)
    (p base a table t prev : Term n) (h : Procedure slot Δ (D.certified p base a table t prev)) :
    Procedure slot Δ (D.cycled p a table t) := by
  apply Cycle.transfer gt bound
  · rw [Cycle.subMotion]
    exact h.conjLeft.conjRight
  · rw [Cycle.subStart]
    exact h.conjRight

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded