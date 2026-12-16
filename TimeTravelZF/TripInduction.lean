import TimeTravelZF.TripReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

/-- A list property with two fixed number parameters. Substitution lets
the same property be used under the arithmetic induction binder. -/
structure Law where
  claim : {k : Nat} → Term k → Term k → Term k → Formula k
  free : ∀ {k} (g a b : Term k), QuantifierFree (claim g a b)
  subst : ∀ {k l} (g a b : Term k) (σ : Fin k → Term l),
    (claim g a b).subst σ = claim (g.subst σ) (a.subst σ) (b.subst σ)

namespace Law
variable (L : Law)

def move {g h : Term n} (e : Proof Δ (.eq g h)) (ok : Proof Δ (L.claim g a b)) :
    Proof Δ (L.claim h a b) := by
  let P := L.claim (.var 0) (rise a) (rise b)
  have inst (v : Term n) : P.instantiate v = L.claim v a b := by
    simp only [P,Formula.instantiate,L.subst,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  exact .replace P e (by rw [inst]; exact ok)

structure Rules where
  nil : ∀ {k} {Γ : List (Formula k)} (a b : Term k), Proof Γ (L.claim .zero a b)
  cons : ∀ {k} {Γ : List (Formula k)} (x g a b : Term k),
    Proof Γ (L.claim g a b) → Proof Γ (L.claim (push x g) a b)

def failure (g a b i : Term n) :=
  Formula.conj (L.claim (after g i) a b).neg (Internal.lower (.binary .sub g i) (after g i))

def nonempty (r : L.Rules) (bad : Proof Δ (L.claim t a b).neg) : Proof Δ (nonzeroTerm t) :=
  .impIntro (.impElim (PRA.under _ bad) (L.move (assumeEq : Proof (.eq t .zero :: Δ) (.eq t .zero)).symmEq
    (r.nil a b)))

def advance (r : L.Rules) (g a b i : Term n) (h : Proof Δ (L.failure g a b i)) :
    Proof Δ (L.failure g a b (.unary .succ i)) := by
  let p := after g i
  let q := after g (.unary .succ i)
  have bad := Proof.conjLeft h
  have live := L.nonempty r bad
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases p Fin.elim0) (.refl _))
  have cell := (mapTwo .nodeCode (.refl (hd p)) step).eqTrans (PairRange.nonempty live)
  refine .conjIntro (.impIntro ?_) (nextFit g i live (.conjRight h))
  exact .impElim (PRA.under _ bad) (L.move (PRA.under _ cell)
    (r.cons (hd p) q a b (.logical (.premise .zero))))

def prove (r : L.Rules) (g a b : Term n) : Proof Δ (L.claim g a b) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  let Γ := (L.claim g a b).neg :: Δ
  let A := L.failure (rise g) (rise a) (rise b) (.var 0)
  have h : Proof Γ (.all A) := by
    refine .induction A (.conj (.imp (L.free _ _ _) .falsum) (.eq _ _)) ?_ ?_
    · simp only [A,failure,after,Internal.lower,Formula.neg,Formula.instantiate,Formula.subst,
        L.subst,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
      have bad : Proof Γ (L.claim g a b).neg := .logical (.premise .zero)
      exact .conjIntro (.impIntro (.impElim (PRA.under _ bad)
        (L.move (walkZero headP g) (.logical (.premise .zero))))) (startFit g)
    · simp only [A,failure,after,Internal.lower,Formula.neg,atSuccessor,Formula.subst,
        L.subst,Term.subst_binary,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (L.advance r (rise g) (rise a) (rise b) (.var 0) (.logical (.premise .zero)))
  have endCase : Proof Γ (L.failure g a b g) := by
    simpa only [A,failure,after,Internal.lower,Formula.neg,Formula.instantiate,Formula.subst,
      L.subst,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h
  exact .absurd (.impElim (L.nonempty r (.conjLeft endCase)) (finalZero g (.conjRight endCase)))

end Law

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
