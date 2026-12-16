import TimeTravelZF.AddressFormula
import TimeTravelZF.WitnessStack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan

/-- For a rule with tag j, the only target deductions needed are the
address check and its associated witness check, combined in test. -/
structure Constructor (j : Nat) (make test : Program 3) where
  derive : ∀ {m : Nat} {Γ : List (Formula m)} (p d l t a b : Term m),
    let x := atFrame (.numeral j) p d l
    let s := Term.binary (checkerBranches j) x t
    Proof Γ (inScope d l) → Proof Γ (nonzeroTerm s) → Proof Γ (inputOK test s a b) →
    Proof Γ (.eq (.ternary test x (addressFormula j p l (hd a) (hd (tl a)))
      (witnessValue make (premiseCount j) x b)) .one)

variable {make : Nat → Program 3} {test : Program 3}

def rowFromConstructor {j : Nat} (lt : j < 11) (c : Constructor j (make j) test) :
    RowRule j (executableBranches j) (witnessBranches make j) test where
  derive := by
    intro m Γ p d l t a b x _ scope live ok
    exact (mapThree test (.refl x) (addressEq j lt _ _ _ _ _)
      (witnessEq (make j) _ (countBound j) x b)).eqTrans (c.derive p d l t a b scope live ok)

def allConstructors (c : ∀ j, j < 11 → Constructor j (make j) test) :
    Translation (witnessBranches make) test where
  arity := by
    intro j _ m Γ f a
    exact witnessPops (make j) _ (countBound j) f a
  rule := fun j lt => rowFromConstructor lt (c j lt)

def witnessCompiler (make : Nat → Program 3) :=
  ZF.ScriptStack.compiler (dispatch (witnessBranches make) 11 tagProgram)

def rootCertificate (c : ∀ j, j < 11 → Constructor j (make j) test) (p : Term n)
    (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.eq (.ternary test (frame p .zero .zero)
      (.unary (ZF.ScriptStack.compiler Source.sourceBuilder) p)
      (.unary (witnessCompiler make) p)) .one) :=
  compiledRow (allConstructors c) p ok

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
