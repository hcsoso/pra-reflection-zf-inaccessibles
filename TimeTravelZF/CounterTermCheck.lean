import TimeTravelZF.CounterTermPair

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


def Rich.checking (env : Rich Δ xs d g) : Environment Δ xs d g true where
  scope := env.scope
  values := env.values
  cover := env.cover
  omegaWhen _ := env.omegaHere

def Environment.rich (env : Environment Δ xs d g true) : Rich Δ xs d g where
  scope := env.scope
  values := env.values
  cover := env.cover
  omegaHere := env.omegaWhen rfl

def MatrixCheck (xs : List (Term n)) (δ : Signed.Formula) :=
  Checks xs (NumberTerms.formula xs δ) (matrixCode xs.length δ) true

namespace Graph.Atom
variable {a₁ a₂ : Signed.Term}

def formula (lt : Bool) (a b : Signed.Term) : Signed.Formula :=
  .atom (if lt then .lt a b else .eq a b)

theorem render (lt : Bool) (a b : Signed.Term) (ρ : Rename.Slots n) (k : Nat) :
    Pattern.code ρ Term.numeral (matrix lt a b) = matrixCode k (formula lt a b) := by
  unfold matrix pair body
  rw [shiftedValue,shiftedValue]
  cases lt <;> simp only [Pattern.code,Pattern.quoted] <;> rfl

def decision (lt : Bool) (x y : Term n) : Decision (test lt x y) :=
  match lt with
  | true => Branch.decideLt x y
  | false => Decision.equality x y

def check (lt : Bool) (c : Meaning xs (value a₁) (NumberTerms.expr xs a₁))
    (d : Meaning xs (value a₂) (NumberTerms.expr xs a₂)) :
    MatrixCheck xs (formula lt a₁ a₂) := by
  let x := NumberTerms.expr xs a₁
  let y := NumberTerms.expr xs a₂
  let yes := positive lt c d
  let no := negative lt c d
  have e : NumberTerms.formula xs (formula lt a₁ a₂) = test lt x y := by cases lt <;> rfl
  unfold MatrixCheck
  rw [e,← render lt a₁ a₂ (Strict.slots x y)]
  exact ⟨decision lt x y,yes.program,yes.cost,no.program,no.cost,
    fun b env h mem => yes.run b env.rich (.cons mem .nil) h,
    fun b env h mem => no.run b env.rich (.cons mem .nil) h⟩

end Graph.Atom

namespace Graph

def atomFragment : Signed.Atom → Bool
  | .eq a b | .lt a b => unary a && unary b

def fragment : Signed.Formula → Bool
  | .atom a => atomFragment a
  | .neg a => fragment a
  | .conj a b => fragment a && fragment b
  | .ex _ => false

def atomic (xs : List (Term n)) (a : Signed.Atom) (h : atomFragment a = true)
    (ok : a.arity ≤ xs.length) : MatrixCheck xs (.atom a) := by
  cases a with
  | eq a b =>
    have test := Bool.and_eq_true_iff.mp h
    have bounds := Nat.max_le.mp ok
    exact Atom.check false (evaluate xs a test.1 bounds.1) (evaluate xs b test.2 bounds.2)
  | lt a b =>
    have test := Bool.and_eq_true_iff.mp h
    have bounds := Nat.max_le.mp ok
    exact Atom.check true (evaluate xs a test.1 bounds.1) (evaluate xs b test.2 bounds.2)

def compile (xs : List (Term n)) : (δ : Signed.Formula) → fragment δ = true →
    δ.arity ≤ xs.length → MatrixCheck xs δ
  | .atom a, h, ok => atomic xs a h ok
  | .neg a, h, ok => Checks.neg (compile xs a h ok)
  | .conj a b, h, ok => by
    have test := Bool.and_eq_true_iff.mp h
    have bounds := Nat.max_le.mp ok
    exact Checks.conj (compile xs a test.1 bounds.1) (compile xs b test.2 bounds.2)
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

def runMatrix (c : MatrixCheck (inputs k) δ) : AtInstance k δ c.noCode c.noCost := by
  intro h
  refine c.negative _ (richInstance h).checking (falseInstance k δ) ?_
  rw [inputCount]
  exact h.matrixHere

noncomputable def reflectTest (ok : (universal δ).arity ≤ k)
    (c : MatrixCheck (inputs k) δ) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) :=
  reflectInstance ok (runMatrix c)

/-- Uniform number parameters and one universal quantifier, with
arbitrary Boolean combinations of comparisons of unary terms. -/
noncomputable def reflectSuccessor (h : Graph.fragment δ = true) (ok : (universal δ).arity ≤ k) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) := by
  refine reflectTest ok (Graph.compile _ δ h ?_)
  rw [inputCount]
  simp only [universal,Signed.Formula.arity] at ok
  omega

end TimeTravelZF.ZFReduction
