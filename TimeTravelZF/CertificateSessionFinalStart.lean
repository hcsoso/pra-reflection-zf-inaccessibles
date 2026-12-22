import TimeTravelZF.CertificateSessionFinalReturn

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


namespace Final

def certifyStart (room : Guarded.Return.Room D.k slot) (size : SessionRoom D.k slot)
    (p labels base aux table u t j : Term n) (src : History.Row n)
    (ready : Procedure slot Δ (Slot.trialReady D p labels src)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    Procedure slot Δ (.imp (D.contract n) (.imp (Slot.finalRegister D x table u)
      (.imp (D.missed x j) (.imp (.eq (clock t) (fst u)) (.imp (D.active x table t)
        (D.certified p base x table (D.loop x t j) src.tape)))))) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  refine .impElim (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))) ready
  refine certify (D := D) (base := base) (aux := aux) (p := p) (src := src)
    (labels := labels) (table := table) (t := t) (j := j)
    room.toLoadRoom size.retention size.pairs
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))) ?_
  exact numerical (D := D) room size.reentry x table u t j
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Final
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded