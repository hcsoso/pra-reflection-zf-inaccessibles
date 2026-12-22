import TimeTravelZF.CertificateScanTableLiteralRoute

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

/-- A returning service creates a strictly later occurrence when its
initial clock is the index of the last register. -/
def noReturn (room : ReentryRoom D.k slot) (a table u t j : Term n)
    (last : Procedure slot Δ (Slot.finalRegister D a table u))
    (stamp : Procedure slot Δ (.eq (clock t) (fst u)))
    (back : Procedure slot Δ (D.returning a table t j)) : Procedure slot Δ .falsum := by
  let v := D.loop a t j
  let z := Slot.afterTravel D a t j (D.resumedData a v)
  have raw := presentAt (D := D) (a := a) (table := table) (t := t) (j := j) room back
  unfold present at raw
  dsimp only at raw
  rw [instOccurrence] at raw
  have gt := room.wide
  have e : Procedure slot Δ (.eq (fst z) (.unary .succ (clock v))) :=
    Procedure.first room.fields (.small gt (.refl z))
  have bound := Service.successor gt back.conjRight.conjRight.conjRight
  exact slot.excludeNext D gt a table u z last raw
    (.bound gt (.symm gt e) (.unary gt .succ stamp) bound)

def forces (room : Guarded.Return.Room D.k slot) (re : ReentryRoom D.k slot)
    (a table u t j : Term n) :
    Procedure slot Δ (.imp (D.contract n) (.imp (Slot.finalRegister D a table u)
      (.imp (D.missed a j) (.imp (.eq (clock t) (fst u))
        (.imp (D.active a table t) (D.numerical a table t j)))))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  refine byCases (A := D.numerical a table t j) room.wide
    (.impIntro (.logical (.premise .zero))) (.impIntro ?_)
  refine .impElim (.small room.wide (A := .imp .falsum (D.numerical a table t j)) (.impIntro (.absurd (.logical (.premise .zero))))) ?_
  exact noReturn re a table u t j
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ .zero))))
    (Relative.respond (D := D) (a := a) (table := table) (t := t) (j := j) room
      (.succ (.succ (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise .zero)))

def numerical (room : Guarded.Return.Room D.k slot) (re : ReentryRoom D.k slot)
    (a table u t j : Term n)
    (step : Procedure slot Δ (D.contract n))
    (last : Procedure slot Δ (Slot.finalRegister D a table u))
    (miss : Procedure slot Δ (D.missed a j))
    (stamp : Procedure slot Δ (.eq (clock t) (fst u)))
    (seed : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (D.numerical a table t j) :=
  (((((forces (D := D) (Δ := Δ) room re a table u t j).impElim step).impElim last).impElim miss).impElim stamp).impElim seed

end Final
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded