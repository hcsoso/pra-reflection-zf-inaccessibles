import TimeTravelZF.PairSuccessor

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace PairRange

def atZero : Proof Δ (reconstruct .zero) :=
  ofPair ((low (withinSelf .zero)).eqTrans ((addZero _).eqTrans ((addZero _).eqTrans (mulZero _))))

def atNext (p : Term n) (h : Proof Δ (reconstruct p)) : Proof Δ (reconstruct (.unary .succ p)) := by
  let x := Term.unary .leftCode p
  let y := Term.unary .rightCode p
  exact casesOf (P := lower x y) (Q := upper x y) (Internal.compare x y)
    (nextLow (PRA.under _ h) assumeEq) (nextHigh (PRA.under _ h) assumeEq)

def allPairs (p : Term n) : Proof Δ (reconstruct p) := by
  let A := reconstruct (.var 0 : Term (n+1))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,reconstruct,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst,Fin.cases_zero]
      exact atZero
    · simp only [A,reconstruct,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_unary,Term.subst,Fin.cases_zero]
      exact .impIntro (atNext _ assumeEq)
  simpa only [A,reconstruct,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst,Fin.cases_zero] using Proof.allElim p h

def nonempty {x : Term n} (h : Proof Δ (Formula.eq x .zero).neg) :
    Proof Δ (.eq (.binary .nodeCode (.unary .leftCode (.unary .pred x))
      (.unary .rightCode (.unary .pred x))) x) :=
  (nodeEq _ _).eqTrans ((mapOne .succ (allPairs _)).eqTrans (Proof.impElim (zeroCases _) h).symmEq)

end PairRange

namespace Script

def liveStack {x : Term n} (hx : Proof Δ (Formula.eq x .zero).neg)
    (live : Proof Δ (Formula.eq (cellAt x) .zero).neg) :
    Proof Δ (.eq x (.unary .succ (.binary .nodeCode (front x) (rest x)))) :=
  (Proof.impElim (zeroCases x) hx).eqTrans (mapOne .succ (PairRange.nonempty live).symmEq)

def nodeState (f a : Term n) := Term.unary .succ (.binary .nodeCode f a)

def frontNode (f a : Term n) : Proof Δ (.eq (front (nodeState f a)) f) :=
  (mapOne .leftCode ((mapOne .pred ((predSucc _).eqTrans (nodeEq f a))).eqTrans
    (predSucc _))).eqTrans (pairFields.left _ _)

def restNode (f a : Term n) : Proof Δ (.eq (rest (nodeState f a)) a) :=
  (mapOne .rightCode ((mapOne .pred ((predSucc _).eqTrans (nodeEq f a))).eqTrans
    (predSucc _))).eqTrans (pairFields.right _ _)

namespace Certification
variable (c : Certification)

/-- Local translations can work with an explicit head and tail. No
external promise that the numerical input was a well-formed list is needed. -/
structure NodeRules where
  empty : ∀ {m : Nat} {Γ : List (Formula m)}, Proof Γ (c.valid .one .zero .zero)
  combine : ∀ {m : Nat} {Γ : List (Formula m)} (f t a b : Term m),
    Proof Γ (Formula.eq (.binary c.expand f t) .zero).neg →
    Proof Γ (c.valid (.binary c.expand f t) a b) →
    Proof Γ (c.valid (nodeState f t) (.binary c.build f a) (.binary c.witness f b))

def nodeRules (r : c.NodeRules) : c.Rules where
  empty := r.empty
  active := fun _ a b hx live ok ih =>
    c.transfer (liveStack hx live) (.refl _) (.refl _) (r.combine _ _ a b ok ih)

end Certification
end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
