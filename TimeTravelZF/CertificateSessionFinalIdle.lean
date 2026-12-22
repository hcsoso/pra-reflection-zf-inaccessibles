import TimeTravelZF.CertificateSessionContractConsequence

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

def idle (D : Session) (a table u : Term n) :=
  Formula.all (.imp (.eq (clock (.var 0)) (fst (rise u)))
    (D.active (rise a) (rise table) (.var 0)).neg)

def contradict (h : Procedure slot Δ (idle D a table u)) (t : Term n)
    (stamp : Procedure slot Δ (.eq (clock t) (fst u)))
    (live : Procedure slot Δ (D.active a table t)) : Procedure slot Δ .falsum := by
  have r := Procedure.allElim t h
  simp only [Formula.instantiate,Formula.neg,Formula.subst,activeSub,clock,fst,
    Term.subst_unary,dropRise,Term.subst,Fin.cases_zero] at r
  exact (r.impElim stamp).impElim live

theorem upLast (D : Session) (a table u : Term n) :
    (Slot.finalRegister D a table u).weaken = Slot.finalRegister D (rise a) (rise table) (rise u) := by
  unfold Formula.weaken
  rw [← Formula.subst_var ((Slot.finalRegister D a table u).rename _),Formula.subst_rename,
    Slot.subFinal]
  simp only [rise,← Term.subst_rename,Term.subst_var]

theorem upMiss (D : Session) (a j : Term n) :
    (D.missed a j).weaken = D.missed (rise a) (rise j) := by
  unfold missed
  simp only [Formula.weaken,Formula.neg,Formula.rename,Inputs.passes,Inputs.bad,
    Term.rename_binary,Term.rename_zero]
  have e := Slot.risePacked D a
  unfold rise at e ⊢
  rw [e]

def idleLaw (room : Guarded.Return.Room D.k slot) (re : ReentryRoom D.k slot)
    (a table u j : Term n) :
    Procedure slot Δ (.imp (Slot.finalRegister D a table u) (.imp (D.missed a j)
      (.imp (D.contract n) (.imp (none D a table) (idle D a table u))))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.allIntro ?_))))
  simp only [List.map_cons,contractUp,noneUp,upLast,upMiss]
  exact .impElim (.impElim (.impElim (.impElim
    (closed (D := D) room re (rise a) (rise table) (rise u) (.var 0) (rise j))
      (.logical (.premise (.succ .zero)))) (.logical (.premise .zero)))
      (.logical (.premise (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ .zero))))

end Final
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded