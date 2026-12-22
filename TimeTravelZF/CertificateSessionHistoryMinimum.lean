import TimeTravelZF.CertificateSessionModeBranches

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


namespace CommandProof

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped activeSubst)

/-- A single open minimum deduction. The virtual command and both physical
    channels are those used in the final controller. -/
def minimumClause (D : Session) (cmd : Program 2) (a table t : Term n) :=
  Formula.imp (D.active a table t) (.imp (Service.dispatch D.test t)
    (.imp (skipped t) (.imp (modeAt 2 t) (advances D a table t (.binary cmd a t)))))

theorem minimumClauseSub {m : Nat} (σ : Fin n → Term m)
    (D : Session) (cmd : Program 2) (a table t : Term n) :
    (minimumClause D cmd a table t).subst σ =
      minimumClause D cmd (a.subst σ) (table.subst σ) (t.subst σ) := by
  simp only [minimumClause,Formula.subst,activeSub,Service.dispatchSubst,skipped,Formula.neg,
    activeSubst,modeSubst,advances,Internal.lower,clock,fst,Term.subst_binary,Term.subst_unary]

def minimumLaw (D : Session) (cmd : Program 2) (n : Nat) : Formula n :=
  .all (.all (.all (minimumClause D cmd (.var (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0))))

theorem minimumLawUp (D : Session) (cmd : Program 2) (n : Nat) :
    (minimumLaw D cmd n).weaken = minimumLaw D cmd (n+1) := by
  unfold Formula.weaken
  rw [← Formula.subst_var ((minimumLaw D cmd n).rename _), Formula.subst_rename]
  simp only [minimumLaw,Formula.subst,minimumClauseSub,Term.subst,
    Fin.cases_succ,Fin.cases_zero,Term.rename]

/-- Reopen just the three controller binders after entering the dispatch
    proof. This uses the same variables as the conclusion of the step. -/
def reopenMinimum {cmd : Program 2} {Γ : List (Formula (n+3))}
    (h : Procedure slot Γ (minimumLaw D cmd n).weaken.weaken.weaken) :
    Procedure slot Γ (minimumClause D cmd (.var (Fin.succ (Fin.succ 0)))
      (.var (Fin.succ 0)) (.var 0)) := by
  rw [minimumLawUp, minimumLawUp, minimumLawUp] at h
  unfold minimumLaw at h
  have s := Procedure.allElim (.var (Fin.succ (Fin.succ 0))) h
  simp only [Formula.instantiate,Formula.subst,minimumClauseSub,Term.subst,
    Fin.cases_succ,Fin.cases_zero,Term.rename] at s
  have p := Procedure.allElim (.var (Fin.succ 0)) s
  simp only [Formula.instantiate,Formula.subst,minimumClauseSub,Term.subst,
    Fin.cases_succ,Fin.cases_zero,Term.rename] at p
  simpa only [Formula.instantiate,minimumClauseSub,Term.subst,Fin.cases_succ,
    Fin.cases_zero] using Procedure.allElim (.var 0) p

/-- A local ordinary-arm certificate is also a source of the closed law. -/
def minimumOfArm {cmd : Program 2}
    (h : OrdinaryArm slot D 2 cmd (.var (n := n+3) (Fin.succ (Fin.succ 0)))
      (.var (Fin.succ 0)) (.var 0)) :
    Procedure slot [] (minimumLaw D cmd n) := by
  refine .allIntro (.allIntro (.allIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))))
  exact h (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
