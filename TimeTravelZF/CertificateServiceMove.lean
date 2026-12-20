import TimeTravelZF.CertificateServiceQueue

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Transfer.Funded (Model)
open Frozen Frozen.Services
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open TimeTravelZF.JournalEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming state → sharedState, advanced → sharedAdvance, stateSubst → serviceSubst
variable {n k : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {M : Model} {init : Program 1} {rest fallback scanner : Program 3}
variable {a t u v j table : Term n} {cmd : Program 2}
set_option maxHeartbeats 4000000

variable {A B C : Formula n}

def byCases (gt : 3 < slot.arity) (p : Procedure slot Δ (.imp A B))
    (q : Procedure slot Δ (.imp A.neg B)) : Procedure slot Δ B :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro
    (Gates.split A
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))
      (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))) p) q

def constant (gt : 3 < slot.arity) (p : Procedure slot Δ B) : Procedure slot Δ (.imp A B) :=
  .impElim (.small gt (.impIntro (.impIntro (.logical (.premise (.succ .zero)))))) p

def deny (gt : 3 < slot.arity) (p : Procedure slot Δ (.imp A B)) (q : Procedure slot Δ B.neg) :
    Procedure slot Δ A.neg :=
  .impElim (.impElim (.small gt (.impIntro (.impIntro (.impIntro
    (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))))))) p) q

def move (gt : 3 < slot.arity) (eq : Procedure slot Δ (.eq t u))
    (p : Procedure slot Δ (sharedState M k init rest fallback scanner a table t)) :
    Procedure slot Δ (sharedState M k init rest fallback scanner a table u) := by
  let D := sharedState M k init rest fallback scanner (rise a) (rise table) (.var 0)
  have h : Procedure slot Δ (D.instantiate t) := by
    simp only [D,Formula.instantiate,serviceSubst,dropRise,Term.subst,Fin.cases_zero]
    exact p
  have r := Procedure.changeAt gt D eq h
  simp only [D,Formula.instantiate,serviceSubst,dropRise,Term.subst,Fin.cases_zero] at r
  exact r

def noService (gt : 3 < slot.arity) (eq : Procedure slot Δ (.eq t u))
    (h : Procedure slot Δ (Frozen.serve M k t).neg) : Procedure slot Δ (Frozen.serve M k u).neg := by
  let D := (Frozen.serve M k (.var (n := n+1) 0)).neg
  have p : Procedure slot Δ (D.instantiate t) := by
    simp only [D,Formula.instantiate,Formula.neg,Formula.subst,Frozen.serveSubst,Term.subst,Fin.cases_zero]
    exact h
  have r := Procedure.changeAt gt D eq p
  simp only [D,Formula.instantiate,Formula.neg,Formula.subst,Frozen.serveSubst,Term.subst,Fin.cases_zero] at r
  exact r

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Service
