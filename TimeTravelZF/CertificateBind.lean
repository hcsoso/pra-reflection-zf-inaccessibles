import TimeTravelZF.CertificateProof
import TimeTravelZF.ReverseInduction
import TimeTravelZF.EqualityGate
import TimeTravelZF.TapeRebuild

/-! Lift one local universal-introduction check to an arbitrary number
of binders by quantifier-free induction inside PRA. -/

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate
open PRLogic PRA Program Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}

def wrapped (i x : Term n) := Term.binary closeProgram i x
def bind (x : Term n) := Term.binary .nodeCode (.numeral 4) x

def constantAt {m : Nat} (j : Nat) (xs : Fin m → Term n) :
    Proof Δ (.eq (.app (constNat m j) xs) (.numeral j)) := by
  induction j with
  | zero => exact .equation (.zero xs)
  | succ j ih => exact unaryComp .succ _ xs ih

def initial (x : Term n) : Proof Δ (.eq (wrapped .zero x) x) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact (recBase x (.proj 0) (nodeCode.apply₂ (constNat 3 4) (.proj 1))).eqTrans
    (.equation (.proj 0 xs))

def another (i x : Term n) :
    Proof Δ (.eq (wrapped (.unary .succ i) x) (bind (wrapped i x))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (wrapped i x) (Fin.cases x Fin.elim0))
  exact (recStep i x (.proj 0) (nodeCode.apply₂ (constNat 3 4) (.proj 1))).eqTrans
    (binaryComp _ _ _ xs (constantAt 4 xs) (.equation (.proj 1 xs)))

namespace Generalize
variable (c : Program 3)
def valid (w a p : Term n) := Formula.eq (.ternary c w a p) .one

def Rule := ∀ {m : Nat} {Γ : List (Formula m)} (w a p : Term m),
  Proof Γ (valid c (.unary .succ w) a p) → Proof Γ (valid c w (bind a) (bind p))

def transport {w x a b p q : Term n}
    (e : Proof Δ (.eq w x)) (f : Proof Δ (.eq a b)) (g : Proof Δ (.eq p q))
    (h : Proof Δ (valid c x b q)) : Proof Δ (valid c w a p) :=
  (mapThree c e f g).eqTrans h

def claim (w a p i : Term n) := Formula.imp (valid c w a p) (.imp (lower w i)
  (valid c (.binary .sub w i) (wrapped i a) (wrapped i p)))

def base (w a p : Term n) : Proof Δ (claim c w a p .zero) :=
  .impIntro (.impIntro (transport c (subZero _) (initial _) (initial _)
    (.logical (.premise (.succ .zero)))))

def step (r : Rule c) (w a p i : Term n) :
    Proof Δ (.imp (claim c w a p i) (claim c w a p (.unary .succ i))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  let Γ := lower w (.unary .succ i) :: valid c w a p :: claim c w a p i :: Δ
  have le : Proof Γ (lower w (.unary .succ i)) := .logical (.premise .zero)
  have ih : Proof Γ (claim c w a p i) := .logical (.premise (.succ (.succ .zero)))
  have old := Proof.impElim (Proof.impElim ih (.logical (.premise (.succ .zero)))) (withinPrev le)
  exact transport c (.refl _) (another _ _) (another _ _)
    (r _ _ _ (transport c (Script.gapNext le).symmEq (.refl _) (.refl _) old))

def iterate (r : Rule c) (w a p i : Term n) : Proof Δ (claim c w a p i) := by
  let A := claim c (rise w) (rise a) (rise p) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,claim,valid,wrapped,lower,Formula.instantiate,Formula.subst,Term.subst_ternary,
        Term.subst_binary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact base c _ _ _
    · simp only [A,claim,valid,wrapped,lower,atSuccessor,Formula.subst,Term.subst_ternary,
        Term.subst_binary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact step c r _ _ _ _
  simpa only [A,claim,valid,wrapped,lower,Formula.instantiate,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def close (r : Rule c) (w a p : Term n) :
    Proof Δ (.imp (valid c w a p) (valid c .zero (wrapped w a) (wrapped w p))) :=
  .impIntro (transport c (diffSelf w).symmEq (.refl _) (.refl _)
    (.impElim (.impElim (iterate c r w a p w) (.logical (.premise .zero))) (withinSelf w)))

def closed (r : Rule c) : Proof [] (Formula.close 3
    (.imp (valid c (.var 0) (.var 1) (.var 2))
      (valid c .zero (wrapped (.var 0) (.var 1)) (wrapped (.var 0) (.var 2))))) :=
  Proof.close (close c r _ _ _)

end Generalize
end TimeTravelZF.Arithmetic.Certificate