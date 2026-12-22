import TimeTravelZF.CertificateRestartController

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

/-- The result of a dispatch arm is measured against the original clock. -/
def advances (D : Session) (a table t u : Term n) :=
  Formula.conj (Internal.lower (clock u) (.unary .succ (clock t))) (D.active a table u)

def transport (gt : 3 < slot.arity) (eq : Procedure slot Δ (.eq v u))
    (h : Procedure slot Δ (advances D a table t u)) :
    Procedure slot Δ (advances D a table t v) := by
  let C := advances D (rise a) (rise table) (rise t) (.var 0)
  have inst (r : Term n) : C.instantiate r = advances D a table t r := by
    simp only [C,advances,Formula.instantiate,Formula.subst,Internal.lower,activeSub,
      clock,fst,Term.subst_unary,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst] at h ⊢
  exact Procedure.changeAt gt C (Procedure.symm gt eq) h

/-- Compose two checked branch proofs. Each arm sees only its own test
    result and the prior context. The combined program runs the same test. -/
def branch (gt : 3 < slot.arity) (test yes no : Program 2)
    (hit : Procedure slot (.eq (.binary test a t) .one :: Δ)
      (advances D a table t (.binary yes a t)))
    (miss : Procedure slot ((Formula.eq (.binary test a t) .one).neg :: Δ)
      (advances D a table t (.binary no a t))) :
    Procedure slot Δ (advances D a table t (.binary (Program.ifOne test yes no) a t)) := by
  let A := Formula.eq (.binary test a t) .one
  let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
  have choice (Γ : List (Formula n)) :=
    Gates.choose (slot := slot) gt (Gates.selection
      (ArithmeticRow.refl (Δ := Γ) (.app test σ)) (.refl (.app yes σ)) (.refl (.app no σ)))
  refine Service.byCases (A := A) gt (.impIntro ?_) (.impIntro ?_)
  · exact transport gt ((choice (A :: Δ)).conjLeft.impElim (.logical (.premise .zero))) hit
  · exact transport gt ((choice (A.neg :: Δ)).conjRight.impElim (.logical (.premise .zero))) miss

def inputs (D : Session) (a table t : Term n) :=
  [Service.dispatch D.test t, D.active a table t]

/-- Only one open derivation with three distinguished variables is required.
    The object calculus binds all three before the trial assumptions enter. -/
def checked (D : Session) (slot : Slot 2) (m : Nat) :=
  let x := Term.var (n := m+3) (Fin.succ (Fin.succ 0))
  let y := Term.var (n := m+3) (Fin.succ 0)
  let z := Term.var (n := m+3) 0
  Procedure slot (inputs D x y z) (advances D x y z (.binary D.command x z))

def ofStep (step : Step slot D) : checked D slot n :=
  step (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def close (arm : checked D slot n) : Procedure slot [] (D.contract n) := by
  refine .allIntro (.allIntro (.allIntro (.impIntro (.impIntro ?_))))
  exact arm

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded