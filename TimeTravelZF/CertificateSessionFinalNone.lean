import TimeTravelZF.CertificateSessionFinalTrial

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

/-- The first service and every later service use the same input and table.
The universally bound variable is their final state, independent of how it was reached. -/
def reply (D : Session) (a table t : Term n) :=
  Formula.conj (D.active a table t) (D.called t).neg

def none (D : Session) (a table : Term n) :=
  Formula.all (reply D (rise a) (rise table) (.var 0)).neg

theorem calledSub {m : Nat} (σ : Fin n → Term m) (D : Session) (t : Term n) :
    (D.called t).subst σ = D.called (t.subst σ) := by
  have e := Service.dispatchSubst σ D.test t
  simp only [Service.dispatch,Formula.subst] at e
  exact (Formula.conj.inj e).2

theorem openReply (D : Session) (a table t : Term n) :
    ((reply D (rise a) (rise table) (.var 0)).neg).instantiate t =
      (reply D a table t).neg := by
  simp only [reply,Formula.instantiate,Formula.neg,Formula.subst,activeSub,calledSub,
    dropRise,Term.subst,Fin.cases_zero]

theorem noneUp (D : Session) (a table : Term n) :
    (none D a table).weaken = none D (rise a) (rise table) := by
  let ρ : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun i => i.succ.succ)
  let B := reply D (rise a) (rise table) (.var 0)
  have e : B.rename ρ = B.subst (fun i => .var (ρ i)) := by
    rw [← Formula.subst_var (B.rename ρ),Formula.subst_rename]
    rfl
  have shift (v : Term n) :
      (rise v).subst (fun i => .var (ρ i)) = rise (rise v) := by
    unfold rise
    rw [← Term.subst_var ((v.rename Fin.succ).rename Fin.succ),Term.subst_rename,
      Term.subst_rename,Term.subst_rename]
    rfl
  change Formula.all (B.rename ρ).neg = _
  rw [e]
  simp only [none,B,reply,Formula.neg,Formula.subst,activeSub,calledSub,shift,Term.subst]
  all_goals rfl

def reject (h : Procedure slot Δ (none D a table)) (t : Term n) :
    Procedure slot Δ (reply D a table t).neg := by
  rw [← openReply]
  exact .allElim t h

def closed (room : Guarded.Return.Room D.k slot) (re : ReentryRoom D.k slot)
    (a table u t j : Term n) :
    Procedure slot Δ (.imp (D.contract n) (.imp (none D a table)
      (.imp (Slot.finalRegister D a table u) (.imp (D.missed a j)
        (.imp (.eq (clock t) (fst u)) (D.active a table t).neg))))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  exact .impElim (reject (D := D) (a := a) (table := table)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (D.loop a t j))
    (numerical (D := D) room re a table u t j
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))

end Final
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded