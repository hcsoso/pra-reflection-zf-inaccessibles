import TimeTravelZF.CertificateScreenJournal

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


def transition (D : Session) (x y z : Term n) :=
  Formula.imp (D.active x y z) (.imp (dispatch D.test z)
    (.conj (Internal.lower (clock (.binary D.command x z)) (.unary .succ (clock z)))
      (D.active x y (.binary D.command x z))))

theorem transitionSub {m : Nat} (σ : Fin n → Term m) (D : Session) (x y z : Term n) :
    (D.transition x y z).subst σ =
      D.transition (x.subst σ) (y.subst σ) (z.subst σ) := by
  simp only [transition,Formula.subst,activeSub,Service.dispatchSubst,Internal.lower,
    clock,fst,Term.subst_binary,Term.subst_unary]

def contract (D : Session) (n : Nat) : Formula n :=
  .all (.all (.all (D.transition (.var (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0))))

private theorem renameTerm {m : Nat} (ρ : Fin n → Fin m) (t : Term n) :
    t.rename ρ = t.subst (fun i => .var (ρ i)) := by
  induction t with
  | var => rfl
  | app f xs ih => exact congrArg (Term.app f) (funext ih)

private theorem renameFormula {m : Nat} (ρ : Fin n → Fin m) (A : Formula n) :
    A.rename ρ = A.subst (fun i => .var (ρ i)) := by
  induction A generalizing m with
  | falsum => rfl
  | eq => simp only [Formula.rename,Formula.subst,renameTerm]
  | conj _ _ h g | imp _ _ h g => simp only [Formula.rename,Formula.subst,h,g]
  | all _ h | ex _ h =>
    simp only [Formula.rename,Formula.subst,h]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl

theorem contractUp (D : Session) (n : Nat) :
    (D.contract n).weaken = D.contract (n+1) := by
  simp only [Formula.weaken,renameFormula,contract,Formula.subst,transitionSub,Term.subst,
    Fin.cases_succ,Fin.cases_zero,Term.rename]

private def liftPosition {A : Formula n} {Γ : List (Formula n)} :
    Position Γ A → Position (Γ.map Formula.weaken) A.weaken
  | .zero => .zero
  | .succ i => .succ (liftPosition i)

def liftContract (h : Position Δ (D.contract n)) :
    Position (Δ.map Formula.weaken) (D.contract (n+1)) := by
  rw [← contractUp]
  exact liftPosition h

def useContract (x y z : Term n) (h : Procedure slot Δ (D.contract n)) :
    Procedure slot Δ (D.transition x y z) := by
  unfold contract at h
  have p : Procedure slot Δ (.all (.all (D.transition (rise (rise x))
      (.var (Fin.succ 0)) (.var 0)))) := by
    simpa only [Formula.instantiate,Formula.subst,transitionSub,Term.subst,Fin.cases_succ,
      Fin.cases_zero,Term.rename,rise] using Procedure.allElim x h
  have q : Procedure slot Δ (.all (D.transition (rise x) (rise y) (.var 0))) := by
    have e : (rise (rise x)).subst (fun i => Fin.cases (.var 0) (fun j => (show Term n from Fin.cases y Term.var j).rename Fin.succ) i) = rise x := by
      unfold rise
      rw [Term.subst_rename,Term.subst_rename,renameTerm Fin.succ x]
      rfl
    simpa only [Formula.instantiate,Formula.subst,transitionSub,Term.subst,Fin.cases_succ,
      Fin.cases_zero,e] using! Procedure.allElim y p
  simpa only [Formula.instantiate,transitionSub,dropRise,Term.subst,Fin.cases_zero]
    using Procedure.allElim z q

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded