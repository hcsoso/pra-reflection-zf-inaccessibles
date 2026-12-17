import TimeTravelZF.CounterStrictTrail

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

namespace Strict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h r : Term n}

def conditions (p w d g i : Term n) := Formula.conj (Internal.lower p i)
  (.conj (inScope d g) (present g (counter w i)))

def claim (p w d g b i : Term n) := Formula.imp (conditions p w d (atLevel p w g i) i)
  (segment (script w i) d (atLevel p w g i) b (total w i))

theorem plain (p w d g b i : Term n) : QuantifierFree (claim p w d g b i) :=
  .imp (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _))) (segmentQF _ _ _ _ _)

def firstCase (p w d g b : Term n) : Proof Δ (claim p w d g b .zero) := by
  let P := conditions p w d (atLevel p w g .zero) .zero
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have ctx := Proof.conjRight h
  have sub := baseRun b (.conjLeft ctx) (.conjRight ctx)
  exact .impIntro (moveScript (firstScript w).symmEq (moveLength (firstTotal w).symmEq sub))

def previous (h : Proof Δ (conditions p w d g (.unary .succ i))) :
    Proof Δ (conditions p w d (deeper w i g) i) := by
  have a := fits (Δ := Δ) w (index w i) d
  exact .conjIntro (withinPrev (.conjLeft h)) (.conjIntro
    (scopeCons a (scopeCons (negateFit (negateFit a)) (.conjLeft (.conjRight h))))
    (presentHead _ _))

def transport (e : Proof Δ (.eq h g)) (ok : Proof Δ (conditions p w d g i)) :
    Proof Δ (conditions p w d h i) := by
  have ctx := Proof.conjRight ok
  exact .conjIntro (.conjLeft ok) (.conjIntro
    (liveEq (mapTwo contextScope e.symmEq (.refl d)) (.conjLeft ctx))
    (memTransport e (.refl _) (.conjRight ctx)))

def nextCase (ih : Proof Δ (claim p w d g b i)) :
    Proof Δ (claim p w d g b (.unary .succ i)) := by
  let P := conditions p w d (atLevel p w g (.unary .succ i)) (.unary .succ i)
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have e := levelEq w g (Proof.conjLeft h)
  have sub := moveContext e (Proof.impElim (PRA.under P ih) (transport e (previous h)))
  have ctx := Proof.conjRight h
  have run := growRun (.conjLeft ctx) (.conjRight ctx) sub
  exact .impIntro (moveScript (nextProgram _ _).symmEq (moveLength (nextTotal _ _).symmEq run))

theorem substClaim (σ : Fin m → Term n) (p w d g b i : Term m) :
    (claim p w d g b i).subst σ =
      claim (p.subst σ) (w.subst σ) (d.subst σ) (g.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [claim,conditions,atLevel,path,bundle,script,total,recursor,segment,
    Counter.stack,Script.Scan.frame,TreeScan.push,inScope,present,Internal.lower,nonzeroTerm,
    Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    subCounter]

def iterateClaim (p w d g b : Term n) : Proof Δ (claim p w d g b p) := by
  let A := claim (rise p) (rise w) (rise d) (rise g) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (plain _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
      exact firstCase _ _ _ _ _
    · simp only [A,atSuccessor,substClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (nextCase (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim p all

def refute (b : Term n) (scope : Proof Δ (inScope d g)) (bad : Proof Δ (present g (counter w p))) :
    Proof Δ (segment (script w p) d g b (total w p)) := by
  have h : Proof Δ (conditions p w d g p) := .conjIntro (withinSelf _) (.conjIntro scope bad)
  have e := root (Δ := Δ) p w g
  exact moveContext e (.impElim (iterateClaim _ _ _ _ _) (transport e h))

end Strict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
