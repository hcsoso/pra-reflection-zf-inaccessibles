import TimeTravelZF.CertificateRouteDirectArrival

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


def transitMap (D : Session) (p a table t : Term n) (i : Fin 26) : Term n :=
  let h := History.header (startInput D.fuel D.k p)
  let r := D.row a t
  let s := Frozen.pairState r t
  match i.val with
  | 0 => h.budget | 1 => h.archive | 2 => h.base | 3 => h.height
  | 4 => h.domain | 5 => h.graph
  | 6 => r.log | 7 => r.board | 8 => r.key | 9 => r.marker | 10 => r.amount
  | 11 => r.first | 12 => r.second | 13 => r.domain | 14 => r.graph
  | 15 => r.grade | 16 => r.tape | 17 => table | 18 => s.log | 19 => s.frame
  | 20 => s.body | 21 => s.payload | 22 => s.receiverTree | _ => .zero

theorem transitAddress (D : Session) (p a table t : Term n) :
    address (D.transitMap p a table t 22) = Frozen.callAddress t := rfl

open Frozen.Transit (before requirements subRequirements)

theorem transitEq (D : Session) (p a table t : Term n) :
    (before D.k).subst (D.transitMap p a table t) =
    let h := History.header (startInput D.fuel D.k p)
    let r := D.row a t
    let s := Frozen.pairState r t
    requirements D.k h r table s.log s.frame s.body s.payload s.receiverTree := by
  change (requirements D.k Frozen.Transit.header Frozen.Transit.row (.var 17)
    (.var 18) (.var 19) (.var 20) (.var 21) Frozen.Transit.tree).subst _ = _
  rw [subRequirements]
  rfl

def transitOf (wide : 3 < slot.arity) (p base a table t prev : Term n)
    (h : Procedure slot Δ (D.certified p base a table t prev)) :
    Procedure slot Δ ((before D.k).subst (D.transitMap p a table t)) := by
  rw [transitEq]
  have vis := h.conjLeft.conjLeft.conjLeft
  exact join wide vis.conjLeft (join wide vis.conjRight.conjLeft
    h.conjLeft.conjRight.conjLeft.conjLeft)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded