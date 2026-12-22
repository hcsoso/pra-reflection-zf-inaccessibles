import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedSingle
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs (Test.termEq)
variable {m n l : Nat} {Δ : List (Formula n)}
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
set_option pp.maxSteps 140

/-- The last argument is a proof code. Parameter zero bounds the iteration. -/
structure RowIteration (m : Nat) where
  claim : ∀ {n : Nat}, (Fin (m+1) → Term n) → Term n → Term n → Formula n
  free : ∀ {n : Nat} (v : Fin (m+1) → Term n) (i a : Term n), QuantifierFree (claim v i a)
  sub : ∀ {n l : Nat} (v : Fin (m+1) → Term n) (i a : Term n) (σ : Fin n → Term l),
    (claim v i a).subst σ = claim (fun j => (v j).subst σ) (i.subst σ) (a.subst σ)
  move : ∀ {n : Nat} {Γ : List (Formula n)} (v : Fin (m+1) → Term n) (i : Term n) {a b : Term n},
    Proof Γ (.eq a b) → Proof Γ (claim v i b) → Proof Γ (claim v i a)

namespace RowIteration
variable (P : RowIteration m) {v : Fin (m+1) → Term n} {i a : Term n}

def vars (m : Nat) (j : Fin (m+1)) : Term (m+4) := .var j.succ.succ.succ
def input := Formula.conj (lower (vars m 0) (.unary .succ (.var 0)))
  (P.claim (vars m) (.var 0) (.var 1))
structure Step where
  code : Term (m+4)
  ok : Proof [P.input] (P.claim (vars m) (.unary .succ (.var 0)) code)

variable (s : P.Step)

def seed (a : Term n) (v : Fin (m+1) → Term n) : Fin (m+2) → Term n := Fin.cases a v
def stepProgram := TreeScan.Travel.Inputs.Test.term s.code
def machine := Program.recNat (.proj (0 : Fin (m+2))) (P.stepProgram s)
def build (v : Fin (m+1) → Term n) (a i : Term n) :=
  Term.app (P.machine s) (Fin.cases i (seed a v))
def arguments (v : Fin (m+1) → Term n) (a i : Term n) : Fin (m+4) → Term n :=
  Fin.cases i (Fin.cases (P.build s v a i) (seed a v))

def base (h : Proof Δ (P.claim v .zero a)) : Proof Δ (P.claim v .zero (P.build s v a .zero)) :=
  P.move v _ ((Proof.equation (.recZero (.proj 0) (P.stepProgram s) (seed a v))).eqTrans
    (.equation (.proj 0 (seed a v)))) h

def next (h : Proof Δ (P.claim v i (P.build s v a i)))
    (lt : Proof Δ (lower (v 0) (.unary .succ i))) :
    Proof Δ (P.claim v (.unary .succ i) (P.build s v a (.unary .succ i))) := by
  let ρ := P.arguments s v a i
  have w := PRA.Specialize.closed (Δ := Δ) ρ (show Proof [] (.imp P.input
    (P.claim (vars m) (.unary .succ (.var 0)) s.code)) from .impIntro s.ok)
  have values : (fun j => (vars m j).subst ρ) = v := by
    funext j
    simp only [vars,Term.subst,ρ,arguments,seed,Fin.cases_succ]
  simp only [input,Formula.subst,lower,Term.subst_binary,Term.subst_unary,P.sub,values] at w
  exact P.move v _ ((Proof.equation (.recSucc (.proj 0) (P.stepProgram s) (seed a v) i)).eqTrans
    (TreeScan.Travel.Inputs.Test.termEq ρ s.code)) (w.impElim (.conjIntro lt h))

theorem subBuild (σ : Fin n → Term l) :
    (P.build s v a i).subst σ =
      P.build s (fun j => (v j).subst σ) (a.subst σ) (i.subst σ) := by
  unfold build
  apply congrArg (Term.app (P.machine s))
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (fun t => ?_)) j <;>
    simp only [seed,Fin.cases_zero,Fin.cases_succ]

def law (v : Fin (m+1) → Term n) (a i : Term n) :=
  Formula.imp (P.claim v .zero a) (.imp (lower (v 0) i) (P.claim v i (P.build s v a i)))

theorem subLaw (σ : Fin n → Term l) :
    (P.law s v a i).subst σ = P.law s (fun j => (v j).subst σ) (a.subst σ) (i.subst σ) := by
  simp only [law,Formula.subst,P.sub,lower,Term.subst_binary,Term.subst_zero,subBuild]

def all (v : Fin (m+1) → Term n) (a i : Term n) : Proof Δ (P.law s v a i) := by
  let A := P.law s (fun j => rise (v j)) (rise a) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (P.free _ _ _) (.imp (.eq _ _) (P.free _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (P.base s (.logical (.premise (.succ .zero)))))
    · simp only [A,atSuccessor,subLaw,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro (.impIntro (P.next s ?_ (.logical (.premise .zero)))))
      exact .impElim (.impElim (.logical (.premise (.succ (.succ .zero))))
        (.logical (.premise (.succ .zero)))) (withinPrev (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def finish (h : Proof Δ (P.claim v .zero a)) : Proof Δ (P.claim v (v 0) (P.build s v a (v 0))) :=
  ((P.all s v a (v 0)).impElim h).impElim (withinSelf _)

end RowIteration
end TimeTravelZF.Arithmetic.Certificate
