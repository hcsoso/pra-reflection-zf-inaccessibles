import TimeTravelZF.TripAgreementWidthUnary

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Projection
variable {P Q : Program 3}

def Implies (P Q : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} {x a b : Term m},
    Proof Γ (.eq (.ternary P x a b) .one) → Proof Γ (.eq (.ternary Q x a b) .one)

def guardMap (h : Implies P Q) : Implies (guarded P) (guarded Q) := by
  intro m Γ x a b ok
  exact guardIntro Q (h ((guardOpen P (.logical (.premise .zero))).symmEq.eqTrans (PRA.under _ ok)))

def move (eg : Proof Δ (.eq g h)) (ea : Proof Δ (.eq a x)) (eb : Proof Δ (.eq b y))
    (ok : Proof Δ (Script.Scan.checked P g a b)) : Proof Δ (Script.Scan.checked P h x y) :=
  (mapThree (Script.Scan.check P) (mapOne .succ eg) ea eb).symmEq.eqTrans ok

def failAt (P Q : Program 3) (g a b : Term n) :=
  Formula.conj (Script.Scan.checked P g a b) (Script.Scan.checked Q g a b).neg

def nonempty (bad : Proof Δ (failAt P Q g a b)) : Proof Δ (nonzeroTerm g) := by
  let E := Formula.eq g .zero
  have e : Proof (E :: Δ) E := assumeEq
  have nil := emptyOnly P (move e (.refl _) (.refl _) (PRA.under E (Proof.conjLeft bad)))
  exact .impIntro (.impElim (PRA.under E (.conjRight bad))
    (move e.symmEq (Proof.conjLeft nil).symmEq (Proof.conjRight nil).symmEq (emptyCheck Q)))

def nextTail (g i : Term n) : Proof Δ (.eq (after g (.unary .succ i)) (tl (after g i))) :=
  (walkSucc headP i g).eqTrans (unaryComp .rightCode .pred (Fin.cases (after g i) Fin.elim0) (.refl _))

def failure (P Q : Program 3) (g a b i : Term n) :=
  Formula.conj (failAt P Q (after g i) (after a i) (after b i))
    (Internal.lower (.binary .sub g i) (after g i))

def advance (H : Implies P Q) (g a b i : Term n) (bad : Proof Δ (failure P Q g a b i)) :
    Proof Δ (failure P Q g a b (.unary .succ i)) := by
  have old := Proof.conjLeft bad
  have live := nonempty old
  have cell := PairRange.nonempty live
  have popped := Script.Scan.pop P (move cell.symmEq (.refl _) (.refl _) (.conjLeft old))
  have G := nextTail (Δ := Δ) g i
  have A := nextTail (Δ := Δ) a i
  have B := nextTail (Δ := Δ) b i
  refine .conjIntro (.conjIntro (move G.symmEq A.symmEq B.symmEq popped.rest) (.impIntro ?_))
    (nextFit g i live (.conjRight bad))
  exact .impElim (PRA.under _ (.conjRight old))
    (move (PRA.under _ cell) (PRA.under _ popped.address.symmEq) (PRA.under _ popped.witness.symmEq)
      (Script.Scan.push Q (PRA.under _ (H popped.row))
        (move (PRA.under _ G) (PRA.under _ A) (PRA.under _ B) (.logical (.premise .zero)))))

/-- Project a stronger row checker on three stacks in lockstep. A failing
projection would still fail after dropping all the source frames. -/
def project (H : Implies P Q) (ok : Proof Δ (Script.Scan.checked P g a b)) :
    Proof Δ (Script.Scan.checked Q g a b) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  let Γ := (Script.Scan.checked Q g a b).neg :: Δ
  let A := failure P Q (rise g) (rise a) (rise b) (.var 0)
  have h : Proof Γ (.all A) := by
    refine .induction A (.conj (.conj (.eq _ _) (.imp (.eq _ _) .falsum)) (.eq _ _)) ?_ ?_
    · simp only [A,failure,failAt,Script.Scan.checked,after,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_unary,
        Term.subst_binary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      have G := walkZero (Δ := Γ) headP g
      have X := walkZero (Δ := Γ) headP a
      have Y := walkZero (Δ := Γ) headP b
      exact .conjIntro (.conjIntro (move G.symmEq X.symmEq Y.symmEq (PRA.under _ ok))
        (.impIntro (.impElim (.logical (.premise (.succ .zero)))
          (move (PRA.under _ G) (PRA.under _ X) (PRA.under _ Y) (.logical (.premise .zero))))))
        (startFit g)
    · simp only [A,failure,failAt,Script.Scan.checked,after,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_ternary,Term.subst_unary,
        Term.subst_binary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance H (rise g) (rise a) (rise b) (.var 0) (.logical (.premise .zero)))
  have last : Proof Γ (failure P Q g a b g) := by
    simpa only [A,failure,failAt,Script.Scan.checked,after,Internal.lower,Formula.neg,
      Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_unary,
      Term.subst_binary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim g h
  exact .absurd (.impElim (nonempty (.conjLeft last)) (finalZero g (.conjRight last)))

def inputs (H : Implies P Q) (live : Proof Δ (nonzeroTerm s)) (ok : Proof Δ (inputOK P s a b)) :
    Proof Δ (inputOK Q s a b) := by
  have e := Proof.impElim (zeroCases _) live
  have prev := (mapThree (Script.Scan.check (guarded P)) e.symmEq (.refl _) (.refl _)).eqTrans ok
  exact (mapThree (Script.Scan.check (guarded Q)) e (.refl _) (.refl _)).eqTrans
    (project (guardMap H) prev)

end Projection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
