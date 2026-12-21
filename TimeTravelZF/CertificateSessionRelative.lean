import TimeTravelZF.CertificateSessionContract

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

namespace Relative

def advance (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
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
  have done := ((useContract a table x (Procedure.logical (slot := slot) (.premise step))).impElim ih.conjLeft).impElim yes
  have time := ih.conjRight.impElim yes
  have le := ((Procedure.shiftBound (Γ := Δ) gt (clock (.binary D.command a x)) (clock x) j).impElim
    done.conjLeft).impElim time
  have e : Procedure slot Δ (.eq (clock (.binary D.command a x)) (clock y)) :=
    .unary gt .leftCode (.unary gt .leftCode (.symm gt eq))
  exact join gt (move gt (.symm gt eq) done.conjRight)
    (constant gt (.bound gt e (.small gt (.refl _)) le))

def progress (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
    (ih : Procedure slot Δ (D.invariant a table
      (D.loop a t j) j)) :
    Procedure slot Δ (D.invariant a table
      (D.loop a t (.unary .succ j)) (.unary .succ j)) := by
  refine .impElim (.impIntro (byCases (A := dispatch D.test (D.loop a t j)) room.wide
    (.impIntro ?_) (.impIntro ?_))) ih
  · exact advance room (.succ (.succ step)) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact hold room (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def iterateCalls (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
    (a table t j₁ : Term n) :
    Procedure slot Δ (D.loopClaim a table t j₁) := by
  let A := D.loopClaim (rise a) (rise table) (rise t) (.var 0)
  have all : Procedure slot Δ (.all A) := by
    refine .induction A (D.free _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (join room.wide (move room.wide (.symm room.wide (replay room.wide room.fields D a t))
        (.logical (.premise .zero))) (constant room.wide (Slot.floor slot room.wide _)))
    · simp only [A,atSuccessor,claimSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (progress room (.succ (.succ (liftContract step))) (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,claimSubst,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim j₁ all

def advanceTime (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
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
  have done := ((useContract a table x (Procedure.logical (slot := slot) (.premise step))).impElim ih.conjLeft).impElim yes
  have time := ih.conjRight
  have le := ((retain (Δ := Δ) (Nat.lt_of_lt_of_le retainSmall gt) (clock (.binary D.command a x)) (clock x) (clock t)).impElim
    done.conjLeft).impElim time
  have e : Procedure slot Δ (.eq (clock (.binary D.command a x)) (clock y)) :=
    .unary gt .leftCode (.unary gt .leftCode (.symm gt eq))
  exact join gt (move gt (.symm gt eq) done.conjRight)
    (.bound gt e (.small gt (.refl _)) le)

def keepTime (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
    (ih : Procedure slot Δ (D.retained a table
      (D.loop a t j) t)) :
    Procedure slot Δ (D.retained a table
      (D.loop a t (.unary .succ j)) t) := by
  refine .impElim (.impIntro (byCases (A := dispatch D.test (D.loop a t j)) room.wide
    (.impIntro ?_) (.impIntro ?_))) ih
  · exact advanceTime room (.succ (.succ step)) (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  · exact holdTime room (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def clockBound (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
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
      exact .impIntro (.impIntro (keepTime room (.succ (.succ (liftContract step))) (.impElim (.logical (.premise (.succ .zero)))
        (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,timingSubst,dropRise,Term.subst,Fin.cases_zero] using
    Procedure.allElim j₁ all



open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming keyAt → callKey, waitingAt → awaiting, exclude → noSpecial
def segment (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
    (j : Term n)
    (initial : Procedure slot Δ (D.active a table t)) :
    let u := D.loop a t j
    let pass := Inputs.passes (blockCheck D.k D.policy) j
      (packed D.fuel D.k a)
    Procedure slot Δ (.conj (D.active a table u)
      (.imp pass.neg (dispatch D.test u).neg)) := by
  let u := D.loop a t j
  let q := blockCheck D.k D.policy
  let x := packed D.fuel D.k a
  have run := (iterateCalls (Δ := Δ) room step a table t j).impElim initial
  have last := run.conjLeft
  have accepted : Procedure slot Δ (Inputs.passes q (clock u) x) :=
    last.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  exact join room.wide last (((stopLaw room.wide q x (clock u) j (dispatch D.test u)).impElim
    accepted).impElim run.conjRight)


def respond (room : Guarded.Return.Room D.k slot) (step : Position Δ (D.contract n))
    (initial : Procedure slot Δ (D.active a table t))
    (miss : Procedure slot Δ (D.missed a j))
    (excluded : Procedure slot Δ (D.numerical a table t j).neg) :
    Procedure slot Δ (D.returning a table t j) := by
  have run := segment room step j initial
  have stop := run.conjRight.impElim miss
  have bound := ((clockBound (Δ := Δ) room step a table t j).impElim initial).conjRight
  let z := D.loop a t j
  have call := Service.forceCall (B := D.called z) room.wide run.conjLeft excluded
  refine join room.wide run.conjLeft (join room.wide call (join room.wide ?_ bound))
  refine .impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) stop) call
  exact .impElim (.logical (.premise (.succ (.succ .zero))))
    (join room.wide (.logical (.premise .zero)) (.logical (.premise (.succ .zero))))

end Relative
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded