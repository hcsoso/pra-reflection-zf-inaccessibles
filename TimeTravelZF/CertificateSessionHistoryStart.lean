import TimeTravelZF.CertificateSessionHistoryController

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


/-- The physical policy and its four return programs can be chosen before
    the virtual command, even when the latter uses these programs. -/
theorem samePolicy (D : Session) (cmd : Program 2) :
    ({ D with command := cmd } : Session).policy = D.policy := rfl

theorem sameActions (D : Session) (cmd reg minimum left right collect : Program 2) :
    CommandProof.actions { D with command := cmd } reg minimum left right collect =
      CommandProof.actions D reg minimum left right collect := rfl

namespace Final

/-- The entry time of a service may include the cost of a preliminary
    physical draw. The earlier maximal register is still the reference. -/
def lateIdle (D : Session) (a table u : Term n) :=
  Formula.all (.imp (Internal.lower (clock (.var 0)) (fst (rise u)))
    (D.active (rise a) (rise table) (.var 0)).neg)

def lateContradiction (h : Procedure slot Δ (lateIdle D a table u)) (t : Term n)
    (stamp : Procedure slot Δ (Internal.lower (clock t) (fst u)))
    (live : Procedure slot Δ (D.active a table t)) : Procedure slot Δ .falsum := by
  have r := Procedure.allElim t h
  simp only [Formula.instantiate,Formula.neg,Formula.subst,activeSub,Internal.lower,clock,fst,
    Term.subst_unary,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero] at r
  exact (r.impElim stamp).impElim live

def startAt (stamp : Procedure slot Δ (Internal.lower (clock t) (fst u)))
    (live : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (lateIdle D a table u).neg := by
  refine .impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) stamp) live
  exact lateContradiction (D := D) (a := a) (table := table) (u := u)
    (.logical (.premise .zero)) t (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))

def startNow (gt : 3 < slot.arity) (stamp : Procedure slot Δ (.eq (clock t) (fst u)))
    (live : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (lateIdle D a table u).neg :=
  startAt (D := D) (a := a) (table := table) (t := t) (u := u)
    (.bound gt (.small gt (.refl _)) stamp (Service.reflexive gt _)) live

def startAfter (gt : 3 < slot.arity)
    (stamp : Procedure slot Δ (.eq (clock t) (.unary .succ (fst u))))
    (live : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (lateIdle D a table u).neg :=
  startAt (D := D) (a := a) (table := table) (t := t) (u := u)
    (.bound gt (.symm gt stamp) (.small gt (.refl _))
      (CommandProof.later gt (Service.reflexive gt _))) live

def startTwice (gt : 3 < slot.arity)
    (stamp : Procedure slot Δ (.eq (clock t) (.unary .succ (.unary .succ (fst u)))))
    (live : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (lateIdle D a table u).neg :=
  startAt (D := D) (a := a) (table := table) (t := t) (u := u)
    (.bound gt (.symm gt stamp) (.small gt (.refl _))
      (CommandProof.later gt (CommandProof.later gt (Service.reflexive gt _)))) live

private def joinClock {x y z : Term n} (gt : 3 < slot.arity)
    (h : Procedure slot Δ (Internal.lower x y)) (e : Procedure slot Δ (Internal.lower y z)) :
    Procedure slot Δ (Internal.lower x z) := by
  let A : Formula 3 := .imp (Internal.lower (.var 0) (.var 1))
    (.imp (Internal.lower (.var 1) (.var 2)) (Internal.lower (.var 0) (.var 2)))
  have size : Slot.formulaPeak A < 4 := by decide
  have p : Proof [] A := .impIntro (.impIntro (extendBound
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  let σ : Fin 3 → Term n := Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  have r : Procedure slot Δ (A.subst σ) := .fixed σ p (Nat.lt_of_lt_of_le size gt)
  simp only [A,Internal.lower,Formula.subst,Term.subst_binary,Term.subst] at r
  exact (r.impElim h).impElim e

def noLateReturn (room : ReentryRoom D.k slot) (a table u t j : Term n)
    (last : Procedure slot Δ (Slot.finalRegister D a table u))
    (stamp : Procedure slot Δ (Internal.lower (clock t) (fst u)))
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
  have bound := Service.successor gt (joinClock gt back.conjRight.conjRight.conjRight stamp)
  exact slot.excludeNext D gt a table u z last raw
    (.bound gt (.symm gt e) (.small gt (.refl _)) bound)

/-- A successful nonnumerical service after the final clock would make a
    strictly later register. Numerical replies have already been excluded. -/
def lateIdleLaw (room : Guarded.Return.Room D.k slot) (re : ReentryRoom D.k slot)
    (a table u j : Term n) :
    Procedure slot Δ (.imp (Slot.finalRegister D a table u) (.imp (D.missed a j)
      (.imp (D.contract n) (.imp (none D a table) (lateIdle D a table u))))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.allIntro ?_))))
  simp only [List.map_cons,contractUp,noneUp,upLast,upMiss]
  refine .impIntro (.impIntro (noLateReturn (D := D) re (rise a) (rise table)
    (rise u) (.var 0) (rise j) (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ .zero))) ?_))
  exact Relative.respond (D := D) (a := rise a) (table := rise table) (t := .var 0) (j := rise j)
    room (.succ (.succ (.succ .zero))) (.logical (.premise .zero))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (reject (D := D) (a := rise a) (table := rise table)
        (.logical (.premise (.succ (.succ .zero)))) (D.loop (rise a) (.var 0) (rise j)))

end Final
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
