import TimeTravelZF.CertificateSessionStep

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

def advanceTime (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (ih : Procedure slot Δ (D.retained a table
      (D.loop a t j) t))
    (yes : Procedure slot Δ (dispatch D.test (D.loop a t j))) :
    Procedure slot Δ (D.retained a table
      (D.loop a t (.unary .succ j)) t) := by
  let x := D.loop a t j
  let y := D.loop a t (.unary .succ j)
  let gt := room.wide
  have h := (symbolicGate gt D.test j x (Travel.pair a t)).conjLeft.impElim yes
  have eq := (casesAt gt room.fields D a t j).conjLeft.impElim h
  have done := step ih.conjLeft yes
  have time := ih.conjRight
  have le := ((retain (Δ := Δ) (Nat.lt_of_lt_of_le retainSmall gt) (clock (.binary D.command a x)) (clock x) (clock t)).impElim
    done.conjLeft).impElim time
  have e : Procedure slot Δ (.eq (clock (.binary D.command a x)) (clock y)) :=
    .unary gt .leftCode (.unary gt .leftCode (.symm gt eq))
  exact join gt (move gt (.symm gt eq) done.conjRight)
    (.bound gt e (.small gt (.refl _)) le)

def holdTime (room : Guarded.Return.Room D.k slot)
    (ih : Procedure slot Δ (D.retained a table
      (D.loop a t j) t))
    (no : Procedure slot Δ (dispatch D.test (D.loop a t j)).neg) :
    Procedure slot Δ (D.retained a table
      (D.loop a t (.unary .succ j)) t) := by
  let x := D.loop a t j
  let gt := room.wide
  have h := deny gt (symbolicGate gt D.test j x (Travel.pair a t)).conjRight no
  have eq := (casesAt gt room.fields D a t j).conjRight.impElim h
  have e := Procedure.symm gt eq
  exact join gt (move gt e ih.conjLeft)
    (.bound gt (.unary gt .leftCode (.unary gt .leftCode e)) (.small gt (.refl _)) ih.conjRight)

def keepTime (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (ih : Procedure slot Δ (D.retained a table
      (D.loop a t j) t)) :
    Procedure slot Δ (D.retained a table
      (D.loop a t (.unary .succ j)) t) := by
  refine .impElim (.impIntro (byCases (A := dispatch D.test (D.loop a t j)) room.wide
    (.impIntro ?_) (.impIntro ?_))) ih
  · exact advanceTime room step (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact holdTime room (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def clockBound (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (a table t j₁ : Term n) :
    Procedure slot Δ (D.timing a table t j₁) := by
  let A := D.timing (rise a) (rise table) (rise t) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (D.timeFree _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,timingSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (join room.wide (move room.wide (.symm room.wide (replay room.wide room.fields D a t))
        (.logical (.premise .zero))) (.bound room.wide
          (.unary room.wide .leftCode (.unary room.wide .leftCode
            (.symm room.wide (replay room.wide room.fields D a t))))
          (.small room.wide (.refl _)) (reflexive room.wide (clock t))))
    · simp only [A,atSuccessor,timingSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (keepTime room step (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,timingSubst,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim j₁ all

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
