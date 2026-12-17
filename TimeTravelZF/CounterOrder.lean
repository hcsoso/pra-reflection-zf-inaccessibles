import TimeTravelZF.CounterBranches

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


def variableOnly : Signed.Term → Bool
  | .var _ => true
  | _ => false

def comparisonOnly : Signed.Atom → Bool
  | .eq a b | .lt a b => variableOnly a && variableOnly b

def orderOnly : Signed.Formula → Bool
  | .atom a => comparisonOnly a
  | .neg a => orderOnly a
  | .conj a b => orderOnly a && orderOnly b
  | .ex _ => false

def variableIndex : (a : Signed.Term) → variableOnly a = true → {i : Nat // a = .var i}
  | .var i, _ => ⟨i,rfl⟩
  | .zero, h | .succ _, h | .add _ _, h | .mul _ _, h => by contradiction

def atomTest (xs : List (Term n)) (a : Signed.Atom)
    (h : comparisonOnly a = true) (ok : a.arity ≤ xs.length) :
    SignedCheck xs (.atom a) := by
  cases a with
  | eq x y =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,rfl⟩ := variableIndex x hx
    obtain ⟨j,rfl⟩ := variableIndex y hy
    simp only [Signed.Atom.arity,Signed.Term.arity] at ok
    exact Branch.equal (by omega) (by omega)
  | lt x y =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,rfl⟩ := variableIndex x hx
    obtain ⟨j,rfl⟩ := variableIndex y hy
    simp only [Signed.Atom.arity,Signed.Term.arity] at ok
    exact Branch.less (by omega) (by omega)

def orderTest (xs : List (Term n)) : (δ : Signed.Formula) → orderOnly δ = true →
    δ.arity ≤ xs.length → Built xs δ
  | .atom a, h, ok => .leaf (atomTest xs a h ok)
  | .neg a, h, ok => .neg (orderTest xs a h ok)
  | .conj a b, h, ok => by
    have test := Bool.and_eq_true_iff.mp h
    have bounds := Nat.max_le.mp ok
    exact .conj (orderTest xs a test.1 bounds.1) (orderTest xs b test.2 bounds.2)
  | .ex _, h, _ => by contradiction


end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal

namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Evaluation

/-- Reflection for a universal number quantifier over any Boolean
combination of comparisons of variables, with arbitrary parameters. -/
noncomputable def reflectOrder {k : Nat} {δ : Signed.Formula}
    (fragment : orderOnly δ = true) (ok : (universal δ).arity ≤ k) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) := by
  refine reflectChecked ok (orderTest _ δ fragment ?_)
  rw [inputCount]
  simp only [universal,Signed.Formula.arity] at ok
  omega

end TimeTravelZF.ZFReduction
