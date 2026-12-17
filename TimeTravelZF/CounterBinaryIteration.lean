import TimeTravelZF.CounterBinaryProgram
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

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Binary
open Graph.Trace
open Numerals (moveContext moveScript)
open Conflict (subSlots subPattern subScript subCost litSlots)
variable {mul up : Bool} {m : Nat} {i j h : Term n}

open Code
open Strict (recursor)
namespace Scheme
variable (R : Scheme mul up)

def conditions (mul up : Bool) (p w d g i : Term n) := Formula.conj (Internal.lower p i)
  (.conj (inScope d g) (present g (Code.claim mul up w i)))

def claim (p w d g b i : Term n) := Formula.imp (conditions mul up p w d (atLevel mul up p w g i) i)
  (segment (script R w i) d (atLevel mul up p w g i) b (total R w i))

theorem plain (p w d g b i : Term n) : QuantifierFree (claim R p w d g b i) :=
  .imp (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum) (.eq _ _))) (segmentQF _ _ _ _ _)

def firstCase (p w d g b : Term n) : Proof Δ (claim R p w d g b .zero) := by
  let P := conditions mul up p w d (atLevel mul up p w g .zero) .zero
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have ctx := Proof.conjRight h
  have sub := R.baseRun b (.conjLeft ctx) (.conjRight ctx)
  exact .impIntro (moveScript (firstScript R w).symmEq (moveLength (firstTotal R w).symmEq sub))

def previous (mul up : Bool) (h : Proof Δ (conditions mul up p w d g (.unary .succ i))) :
    Proof Δ (conditions mul up p w d (deeper mul up w i g) i) := by
  have a := Code.fits mul up (Δ := Δ) w i d
  exact .conjIntro (withinPrev (.conjLeft h)) (.conjIntro
    (scopeCons a (scopeCons (negateFit (negateFit a)) (.conjLeft (.conjRight h))))
    (presentHead _ _))

def transport (mul up : Bool) (e : Proof Δ (.eq h g)) (ok : Proof Δ (conditions mul up p w d g i)) :
    Proof Δ (conditions mul up p w d h i) := by
  have ctx := Proof.conjRight ok
  exact .conjIntro (.conjLeft ok) (.conjIntro
    (liveEq (mapTwo contextScope e.symmEq (.refl d)) (.conjLeft ctx))
    (memTransport e (.refl _) (.conjRight ctx)))

def nextCase (ih : Proof Δ (claim R p w d g b i)) :
    Proof Δ (claim R p w d g b (.unary .succ i)) := by
  let P := conditions mul up p w d (atLevel mul up p w g (.unary .succ i)) (.unary .succ i)
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have e := levelEq mul up w g (Proof.conjLeft h)
  have sub := moveContext e (Proof.impElim (PRA.under P ih) (transport mul up e (previous mul up h)))
  have ctx := Proof.conjRight h
  have run := R.growRun (.conjLeft ctx) (.conjRight ctx) sub
  exact .impIntro (moveScript (nextProgram R _ _).symmEq (moveLength (nextTotal R _ _).symmEq run))

theorem substClaim (σ : Fin m → Term n) (p w d g b i : Term m) :
    (claim R p w d g b i).subst σ =
      claim R (p.subst σ) (w.subst σ) (d.subst σ) (g.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [claim,conditions,atLevel,path,Code.bundle,script,total,recursor,segment,
    Counter.stack,Script.Scan.frame,TreeScan.push,inScope,present,Internal.lower,nonzeroTerm,
    Formula.neg,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    subCounter]

def iterateClaim (p w d g b : Term n) : Proof Δ (claim R p w d g b p) := by
  let A := claim R (rise p) (rise w) (rise d) (rise g) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (plain R _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
      exact firstCase R _ _ _ _ _
    · simp only [A,atSuccessor,substClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (nextCase R (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
    using Proof.allElim p all

def refute (b : Term n) (scope : Proof Δ (inScope d g)) (bad : Proof Δ (present g (Code.claim mul up w p))) :
    Proof Δ (segment (script R w p) d g b (total R w p)) := by
  have h : Proof Δ (conditions mul up p w d g p) := .conjIntro (withinSelf _) (.conjIntro scope bad)
  have e := root mul up (Δ := Δ) p w g
  exact moveContext e (.impElim (iterateClaim R _ _ _ _ _) (transport mul up e h))


end Scheme
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
