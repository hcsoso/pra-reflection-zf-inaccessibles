import TimeTravelZF.CertificateReadAnswer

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

/-- The two service programs here are the programs before the queue operations. -/
structure Session where
  k : Nat
  fuel : Program 1
  site : Program 1
  test : Program 1
  init : Program 1
  send : Program 3
  reply : Program 3
  scanner : Program 3
  command : Program 2

namespace Session

def active (D : Session) (a table t : Term n) :=
  state D.fuel D.site D.k D.init D.send D.reply D.scanner a table t

theorem activeSub {m : Nat} (σ : Fin n → Term m) (D : Session) (a table t : Term n) :
    (D.active a table t).subst σ = D.active (a.subst σ) (table.subst σ) (t.subst σ) := by
  simp only [active,state,subReady,clock,papers,localData,clauses,fst,snd,Term.subst_unary]

theorem activeFree (D : Session) (a table t : Term n) : QuantifierFree (D.active a table t) := by
  repeat' constructor

def tick (D : Session) : Program 3 :=
  Program.ifOne (Service.test D.test) (D.command.apply₂
    (Program.leftCode.apply₁ (.proj 2)) (.proj 1)) (.proj 1)

def loop (D : Session) (a t j : Term n) :=
  Term.binary (.recNat .rightCode D.tick) j (Travel.pair a t)

def invariant (D : Session) (a table v j : Term n) :=
  Formula.conj (D.active a table v)
    (.imp (dispatch D.test v) (Internal.lower (clock v) j))

def loopClaim (D : Session) (a table t j : Term n) :=
  Formula.imp (D.active a table t) (D.invariant a table (D.loop a t j) j)

def retained (D : Session) (a table v t : Term n) :=
  Formula.conj (D.active a table v) (Internal.lower (clock v) (clock t))

def timing (D : Session) (a table t j : Term n) :=
  Formula.imp (D.active a table t) (D.retained a table (D.loop a t j) t)

theorem claimSubst {m : Nat} (σ : Fin n → Term m) (D : Session) (a table t j : Term n) :
    (D.loopClaim a table t j).subst σ =
      D.loopClaim (a.subst σ) (table.subst σ) (t.subst σ) (j.subst σ) := by
  simp only [loopClaim,invariant,activeSub,Service.dispatchSubst,loop,clock,
    fst,Travel.pair,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem timingSubst {m : Nat} (σ : Fin n → Term m) (D : Session) (a table t j : Term n) :
    (D.timing a table t j).subst σ =
      D.timing (a.subst σ) (table.subst σ) (t.subst σ) (j.subst σ) := by
  simp only [timing,retained,activeSub,loop,clock,
    fst,Travel.pair,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem free (D : Session) (a table t j : Term n) : QuantifierFree (D.loopClaim a table t j) :=
  .imp (D.activeFree _ _ _) (.conj (D.activeFree _ _ _) (.imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))

theorem timeFree (D : Session) (a table t j : Term n) : QuantifierFree (D.timing a table t j) :=
  .imp (D.activeFree _ _ _) (.conj (D.activeFree _ _ _) (.eq _ _))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
