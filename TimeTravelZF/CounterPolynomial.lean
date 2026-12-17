import TimeTravelZF.CounterCompositeTask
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

def evaluateTerm (xs : List (Term n)) : (a : Signed.Term) → a.arity ≤ xs.length →
    Meaning xs (value a) (NumberTerms.expr xs a)
  | .zero, _ => zero xs
  | .var i, hi => by
    have ok : i < xs.length := hi
    exact variableMeaning (i := i) (by simp [NumberTerms.expr,List.getD,List.getElem?_eq_getElem ok])
  | .succ a, ok => next (a := a) ok (evaluateTerm xs a ok)
  | .add a b, ok => Binary.Composite.meaning (a₁ := a) (a₂ := b) false ok
      (evaluateTerm xs a (Nat.max_le.mp ok).1) (evaluateTerm xs b (Nat.max_le.mp ok).2)
  | .mul a b, ok => Binary.Composite.meaning (a₁ := a) (a₂ := b) true ok
      (evaluateTerm xs a (Nat.max_le.mp ok).1) (evaluateTerm xs b (Nat.max_le.mp ok).2)

def polynomial : Signed.Formula → Bool
  | .atom _ => true
  | .neg a => polynomial a
  | .conj a b => polynomial a && polynomial b
  | .ex _ => false

def polynomialAtom (xs : List (Term n)) (a : Signed.Atom)
    (ok : a.arity ≤ xs.length) : MatrixCheck xs (.atom a) := by
  cases a with
  | eq a b =>
    exact Atom.check false (evaluateTerm xs a (Nat.max_le.mp ok).1)
      (evaluateTerm xs b (Nat.max_le.mp ok).2)
  | lt a b =>
    exact Atom.check true (evaluateTerm xs a (Nat.max_le.mp ok).1)
      (evaluateTerm xs b (Nat.max_le.mp ok).2)

def compilePolynomial (xs : List (Term n)) : (δ : Signed.Formula) → polynomial δ = true →
    δ.arity ≤ xs.length → MatrixCheck xs δ
  | .atom a, _, ok => polynomialAtom xs a ok
  | .neg a, h, ok => Checks.neg (compilePolynomial xs a h ok)
  | .conj a b, h, ok => by
    have test := Bool.and_eq_true_iff.mp h
    have bounds := Nat.max_le.mp ok
    exact Checks.conj (compilePolynomial xs a test.1 bounds.1) (compilePolynomial xs b test.2 bounds.2)
  | .ex _, h, _ => by contradiction

end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal

namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Evaluation

variable {k : Nat} {δ : Signed.Formula}

/-- Reflection for one universal quantifier over an arbitrary Boolean
combination of polynomial equalities and strict inequalities. -/
noncomputable def reflectPolynomial (h : Graph.polynomial δ = true) (ok : (universal δ).arity ≤ k) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) := by
  refine reflectTest ok (Graph.compilePolynomial _ δ h ?_)
  rw [inputCount]
  simp only [universal,Signed.Formula.arity] at ok
  omega

end TimeTravelZF.ZFReduction
