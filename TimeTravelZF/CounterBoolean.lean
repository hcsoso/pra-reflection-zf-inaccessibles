import TimeTravelZF.CounterDecision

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

def SignedCheck (xs : List (Term n)) (A : Signed.Formula) :=
  Checks xs (NumberTerms.formula xs A) (matrixCode xs.length A)

/-- Each leaf supplies both directions, since a negation may switch them. -/
inductive Built (xs : List (Term n)) : Signed.Formula → Type where
  | leaf {A} : SignedCheck xs A → Built xs A
  | neg {A} : Built xs A → Built xs (.neg A)
  | conj {A B} : Built xs A → Built xs B → Built xs (.conj A B)

def Built.compile : {A : Signed.Formula} → Built xs A → SignedCheck xs A
  | _, .leaf c => c
  | _, .neg a => Checks.neg a.compile
  | _, .conj a b => Checks.conj a.compile b.compile

def diagonal (xs : List (Term n)) (i : Nat) (hi : i < xs.length) :
    SignedCheck xs (.atom (.eq (.var i) (.var i))) := by
  let r := (ZFReduction.selfProof (m := xs.length+1) (Γ := []) i (by omega)).compile
    (n := n) Term.numeral Term.numeral
  refine ⟨Decision.equality (NumberTerms.expr xs (.var i)) (NumberTerms.expr xs (.var i)),
    r.program, r.cost, .zero, .zero, ?_, ?_⟩
  · intro Δ d g b env _ mem
    refine r.run b env.cover env.scope (.cons ?_ .nil)
    rw [Pattern.code, Pattern.quoted]
    exact mem
  · intro Δ d g b env bad _
    exact .absurd (.impElim bad (.refl (NumberTerms.expr xs (.var i))))

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal

namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Evaluation

variable {k : Nat} {δ : Signed.Formula}

def instanceEnv (h : Instance k δ) :
    Script.Counter.Evaluation.Environment (assumptions k δ) (inputs k)
      (.unary .succ (matrixFocus k δ).depth) (actual k δ) where
  scope := h.scope
  values := boundValues k δ
  cover := by rw [inputCount]; exact instanceCover k δ

def checkedAtInstance (c : SignedCheck (inputs k) δ) : AtInstance k δ c.noCode c.noCost := by
  intro h
  have m : Proof (assumptions k δ) (present (actual k δ) (matrixCode (inputs k).length δ)) := by
    rw [inputCount]
    exact h.matrixHere
  exact c.negative _ (instanceEnv h) (falseInstance k δ) m

noncomputable def reflectChecked (ok : (universal δ).arity ≤ k) (c : Built (inputs k) δ) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) :=
  reflectInstance ok (checkedAtInstance c.compile)

end TimeTravelZF.ZFReduction
