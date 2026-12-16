import TimeTravelZF.ReverseAlignment

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script

/-- The second combining program can retain derivation data that the
executable address omits. Both traverse exactly the same frames. -/
structure Certification where
  expand : Program 2
  build : Program 2
  witness : Program 2
  check : Program 3

namespace Certification
variable (c : Certification)

def valid (x a b : Term n) := Formula.eq (.ternary c.check x a b) .one

structure Rules where
  empty : ∀ {m : Nat} {Γ : List (Formula m)}, Proof Γ (c.valid .one .zero .zero)
  active : ∀ {m : Nat} {Γ : List (Formula m)} (x a b : Term m),
    Proof Γ (Formula.eq x .zero).neg →
    Proof Γ (Formula.eq (cellAt x) .zero).neg →
    Proof Γ (Formula.eq (.binary c.expand (front x) (rest x)) .zero).neg →
    Proof Γ (c.valid (.binary c.expand (front x) (rest x)) a b) →
    Proof Γ (c.valid x (.binary c.build (front x) a) (.binary c.witness (front x) b))

def transfer {x y a u b v : Term n} (ex : Proof Δ (.eq x y))
    (ea : Proof Δ (.eq a u)) (eb : Proof Δ (.eq b v)) (h : Proof Δ (c.valid y u v)) :
    Proof Δ (c.valid x a b) :=
  (mapThree c.check ex ea eb).eqTrans h

def atIndex (p s j : Term n) := c.valid (stackAt c.expand j s)
  (builtAt c.build c.expand p s j) (builtAt c.witness c.expand p s j)

def last (r : c.Rules) (p s : Term n) (ok : Proof Δ (.eq (stackAt c.expand p s) .one)) :
    Proof Δ (c.atIndex p s p) :=
  c.transfer ok (builtStart _ _ _ _) (builtStart _ _ _ _) r.empty

def earlier (r : c.Rules) (p s j : Term n)
    (ok : Proof Δ (.eq (stackAt c.expand p s) .one))
    (le : Proof Δ (lower p (.unary .succ j)))
    (ih : Proof Δ (c.atIndex p s (.unary .succ j))) : Proof Δ (c.atIndex p s j) := by
  let P := Formula.eq (cellAt (stackAt c.expand j s)) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · have e : Proof (P :: Δ) P := assumeEq
    exact c.transfer (Proof.conjLeft (noVisit _ _ _ e)).symmEq
      (builtIdle _ _ _ _ _ e) (builtIdle _ _ _ _ _ e) (PRA.under _ ih)
  · have live : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
    have hx := noFailure c.expand ok (withinPrev le)
    have hy := acceptedExpansion c.expand (PRA.under _ ok) (PRA.under _ le) live
    have step := Proof.conjLeft (visit c.expand j s live)
    have child := c.transfer step.symmEq (.refl _) (.refl _) (PRA.under _ ih)
    have parent := r.active _ _ _ (PRA.under _ hx) live hy child
    exact c.transfer (.refl _) (builtVisit _ _ _ _ _ (PRA.under _ le) live)
      (builtVisit _ _ _ _ _ (PRA.under _ le) live) parent

def indexEq (p s : Term n) {i j : Term n} (e : Proof Δ (.eq i j))
    (h : Proof Δ (c.atIndex p s i)) : Proof Δ (c.atIndex p s j) := by
  have logEq := mapOne .rightCode (mapTwo (ZF.ScriptStack.logRun (scriptStep c.expand))
    e.symmEq (.refl s))
  exact c.transfer (mapTwo (scriptRun c.expand) e.symmEq (.refl s))
    (valuesCongr _ _ logEq) (valuesCongr _ _ logEq) h

def inductionClaim (p s i : Term n) :=
  Formula.imp (.eq (stackAt c.expand p s) .one)
    (.imp (lower p i) (c.atIndex p s (.binary .sub p i)))

def firstCase (r : c.Rules) (p s : Term n) : Proof Δ (c.inductionClaim p s .zero) :=
  .impIntro (.impIntro (c.indexEq p s (subZero p).symmEq
    (c.last r p s (.logical (.premise (.succ .zero))))))

def nextCase (r : c.Rules) (p s i : Term n) :
    Proof Δ (.imp (c.inductionClaim p s i) (c.inductionClaim p s (.unary .succ i))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  let A := Formula.eq (stackAt c.expand p s) .one
  let Γ := lower p (.unary .succ i) :: A :: c.inductionClaim p s i :: Δ
  have bound : Proof Γ (lower p (.unary .succ i)) := .logical (.premise .zero)
  have ok : Proof Γ A := .logical (.premise (.succ .zero))
  have ih : Proof Γ (c.inductionClaim p s i) := .logical (.premise (.succ (.succ .zero)))
  have prior := Proof.impElim (Proof.impElim ih ok) (withinPrev bound)
  exact c.earlier r p s _ ok (beforeBound bound) (c.indexEq p s (gapNext bound) prior)

end Certification
end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
