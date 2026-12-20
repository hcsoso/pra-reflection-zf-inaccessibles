import TimeTravelZF.CertificateSessionQueue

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

def Step (slot : Slot 2) (D : Session) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {x y z : Term m},
    Procedure slot Γ (D.active x y z) →
    Procedure slot Γ (dispatch D.test z) →
    Procedure slot Γ (Formula.conj (Internal.lower (clock (.binary D.command x z)) (.unary .succ (clock z))) (D.active x y (.binary D.command x z)))

def advance (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (ih : Procedure slot Δ (D.invariant a table
      (D.loop a t j) j))
    (yes : Procedure slot Δ (dispatch D.test (D.loop a t j))) :
    Procedure slot Δ (D.invariant a table
      (D.loop a t (.unary .succ j)) (.unary .succ j)) := by
  let x := D.loop a t j
  let y := D.loop a t (.unary .succ j)
  let gt := room.wide
  have h := (symbolicGate gt D.test j x (Travel.pair a t)).conjLeft.impElim yes
  have eq := (casesAt gt room.fields D a t j).conjLeft.impElim h
  have done := step ih.conjLeft yes
  have time := ih.conjRight.impElim yes
  have le := ((Procedure.shiftBound (Γ := Δ) gt (clock (.binary D.command a x)) (clock x) j).impElim
    done.conjLeft).impElim time
  have e : Procedure slot Δ (.eq (clock (.binary D.command a x)) (clock y)) :=
    .unary gt .leftCode (.unary gt .leftCode (.symm gt eq))
  exact join gt (move gt (.symm gt eq) done.conjRight)
    (constant gt (.bound gt e (.small gt (.refl _)) le))

def hold (room : Guarded.Return.Room D.k slot)
    (ih : Procedure slot Δ (D.invariant a table
      (D.loop a t j) j))
    (no : Procedure slot Δ (dispatch D.test (D.loop a t j)).neg) :
    Procedure slot Δ (D.invariant a table
      (D.loop a t (.unary .succ j)) (.unary .succ j)) := by
  let x := D.loop a t j
  let gt := room.wide
  have h := deny gt (symbolicGate gt D.test j x (Travel.pair a t)).conjRight no
  have eq := (casesAt gt room.fields D a t j).conjRight.impElim h
  have e := Procedure.symm gt eq
  have r := noService gt e no
  refine join gt (move gt e ih.conjLeft) ?_
  exact .impElim (.small gt (.impIntro (.impIntro (.absurd
    (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))) r

def progress (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (ih : Procedure slot Δ (D.invariant a table
      (D.loop a t j) j)) :
    Procedure slot Δ (D.invariant a table
      (D.loop a t (.unary .succ j)) (.unary .succ j)) := by
  refine .impElim (.impIntro (byCases (A := dispatch D.test (D.loop a t j)) room.wide
    (.impIntro ?_) (.impIntro ?_))) ih
  · exact advance room step (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact hold room (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def iterateCalls (room : Guarded.Return.Room D.k slot) (step : Step slot D)
    (a table t j₁ : Term n) :
    Procedure slot Δ (D.loopClaim a table t j₁) := by
  let A := D.loopClaim (rise a) (rise table) (rise t) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (D.free _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (join room.wide (move room.wide (.symm room.wide (replay room.wide room.fields D a t))
        (.logical (.premise .zero))) (constant room.wide (Slot.floor slot room.wide _)))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (progress room step (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim j₁ all

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
