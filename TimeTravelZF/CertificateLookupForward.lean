import TimeTravelZF.CertificateLookupStep

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (drop)
open Script.Scan (nonzeroTerm)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c t x y p l d e r : Term n}
variable {f : Program 1}
set_option maxHeartbeats 2000000


def invariant (safe : Safe f) (d e : Term n) :=
  Formula.imp (inputs e) (.imp (active d e) (state f d (run safe d e) e))

theorem free (safe : Safe f) (d e : Term n) : QuantifierFree (invariant safe d e) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.imp (.imp (.eq _ _) .falsum) (.eq _ _))

def next (safe : Safe f) (h : Proof Δ (invariant safe d e)) :
    Proof Δ (invariant safe (.unary .succ d) e) := by
  refine .impIntro (.impIntro ?_)
  let Γ := active (.unary .succ d) e :: inputs e :: Δ
  have u : Proof Γ (inputs e) := .logical (.premise (.succ .zero))
  have v : Proof Γ (active (.unary .succ d) e) := .logical (.premise .zero)
  have old : Proof Γ (active d e) :=
    .impIntro (.impElim (PRA.under _ v) ((dropNext d (L e)).eqTrans
      ((popMap (.logical (.premise .zero))).eqTrans TreeScan.Env.popZero)))
  exact tick safe (.conjIntro u (.conjIntro v
    (((PRA.under _ (PRA.under _ h)).impElim u).impElim old)))

theorem specialize (safe : Safe f) (d e : Term (n+1)) {m : Nat} (σ : Fin (n+1) → Term m) :
    (invariant safe d e).subst σ = invariant safe (d.subst σ) (e.subst σ) := by
  simp only [invariant,run,inputs,active,state,checked,seq,goal,lookup,atAddress,prepare,Bool.false_eq_true,↓reduceIte,result,
    instanceOf,arrow,cons,W,G,T,L,seed,head,rest,drop,envOk,expression,nonzeroTerm,
    Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,numberSubst]
  <;> rfl

def verify (safe : Safe f) (d e : Term n) : Proof Δ (invariant safe d e) := by
  let A := invariant safe (.var 0) (rise e)
  have h : Proof Δ (A.instantiate d) := by
    refine .allElim d (.induction A (free safe _ _) ?_ (.impIntro ?_))
    · simp only [A,Formula.instantiate,specialize,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (boot safe (.logical (.premise (.succ .zero)))))
    · simp only [A,atSuccessor,specialize,stepRise,Term.subst,Fin.cases_zero]
      exact next safe (.logical (.premise .zero))
  simpa only [A,Formula.instantiate,specialize,dropRise,Term.subst,Fin.cases_zero] using h

end TimeTravelZF.Arithmetic.Certificate.AnswerCode.Route.Introduction
