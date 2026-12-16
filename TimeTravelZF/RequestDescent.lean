import TimeTravelZF.RenderExists

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan

/-- A request may carry a binder depth and other changing parameters.
Only its numerical rank needs to decrease. -/
structure Descent where
  test : Program 1
  rank : Program 1
  next : Program 1

namespace Descent
variable (c : Descent)

def good (q : Term n) := Formula.eq (.unary c.test q) .one
def size (q : Term n) := Term.unary c.rank q
def child (q : Term n) := Term.unary c.next q
def atStep (q i : Term n) := Term.binary (walk c.next) i q

def Falls (q : Term n) :=
  Formula.conj (c.good (c.child q)).neg
    (Internal.lower (c.size q) (.unary .succ (c.size (c.child q))))

def Step := ∀ {m : Nat} {Γ : List (Formula m)} (q : Term m),
  Proof Γ (c.good q).neg → Proof Γ (c.Falls q)

def invariant (q i : Term n) :=
  Formula.conj (c.good (c.atStep q i)).neg
    (Internal.lower (.binary .sub (c.size q) i) (c.size (c.atStep q i)))

def start (q : Term n) (bad : Proof Δ (c.good q).neg) :
    Proof Δ (c.invariant q .zero) := by
  have w := walkZero (Δ := Δ) c.next q
  refine .conjIntro (.impIntro (.impElim (PRA.under _ bad) ?_)) ?_
  · exact (mapOne c.test (PRA.under _ w.symmEq)).eqTrans assumeEq
  · exact fitOfGap ((addZero _).eqTrans ((mapOne c.rank w).eqTrans (subZero _).symmEq))

def decrease {x y i : Term n} (e : Proof Δ
    (Internal.lower (.binary .sub x i) (.unary .succ y))) :
    Proof Δ (Internal.lower (.binary .sub x (.unary .succ i)) y) := by
  let d := Term.binary .sub (.binary .sub x i) (.unary .succ y)
  have eq := (subSucc x i).eqTrans ((mapOne .pred (e.symmEq.eqTrans (succAdd y d))).eqTrans
    (predSucc _))
  exact fitOfGap eq.symmEq

def advance (step : c.Step) (q i : Term n) (h : Proof Δ (c.invariant q i)) :
    Proof Δ (c.invariant q (.unary .succ i)) := by
  have w := walkSucc (Δ := Δ) c.next i q
  have out := step (c.atStep q i) (Proof.conjLeft h)
  have fit := extendBound (Proof.conjRight h) (Proof.conjRight out)
  refine .conjIntro (.impIntro (.impElim (PRA.under _ (Proof.conjLeft out)) ?_)) ?_
  · exact (mapOne c.test (PRA.under _ w.symmEq)).eqTrans assumeEq
  · exact decrease (extendBound fit (fitOfGap ((addZero _).eqTrans (mapOne .succ (mapOne c.rank w)))))

def run (step : c.Step) (q i : Term n) (bad : Proof Δ (c.good q).neg) :
    Proof Δ (c.invariant q i) := by
  let A := c.invariant (rise q) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.conj (.imp (.eq _ _) .falsum) (.eq _ _)) ?_ ?_
    · simp only [A,invariant,good,size,atStep,Internal.lower,Formula.neg,Formula.instantiate,
        Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact c.start q bad
    · simp only [A,invariant,good,size,atStep,Internal.lower,Formula.neg,atSuccessor,
        Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (c.advance step (rise q) (.var 0) (.logical (.premise .zero)))
  simpa only [A,invariant,good,size,atStep,Internal.lower,Formula.neg,Formula.instantiate,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim i h

def certify (step : c.Step) (q : Term n) : Proof Δ (c.good q) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  let Γ := (c.good q).neg :: Δ
  have h := c.run (Δ := Γ) step q (c.size q) (.logical (.premise .zero))
  have last := step _ (Proof.conjLeft h)
  have fit := extendBound (Proof.conjRight h) (Proof.conjRight last)
  have z := diffSelf (Δ := Γ) (c.size q)
  have impossible := endFit ((mapTwo .add (.refl _) (mapTwo .sub z.symmEq (.refl _))).eqTrans
    (fit.eqTrans z))
  exact .absurd (.impElim (.succNotZero _) impossible)

end Descent
end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
