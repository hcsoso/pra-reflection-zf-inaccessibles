import TimeTravelZF.CounterEqual

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Evaluation.Conflict

variable {k u v : Nat}

def different (u v : Nat) : Signed.Formula := .neg (.atom (.eq (.var u) (.var v)))

theorem inputBound (hu : u < k+1) : u < (inputs k).length := by
  rw [inputCount]
  exact hu

def closeDifferent (hu : u < k+1) (hv : v < k+1) :
    AtInstance k (different u v)
      (translatedProgram (Nat.lt_succ_of_lt (inputBound hu)) (Nat.lt_succ_of_lt (inputBound hv))
        ((inputs k).getD u .zero))
      (translatedCost (Nat.lt_succ_of_lt (inputBound hu)) (Nat.lt_succ_of_lt (inputBound hv))
        ((inputs k).getD u .zero)) := by
  intro h
  let P := Formula.eq ((inputs k).getD u .zero) ((inputs k).getD v .zero)
  have no : Proof (assumptions k (different u v)) P.neg.neg := falseInstance k (different u v)
  have yes : Proof (assumptions k (different u v)) P :=
    .impElim (.peirce (B := .falsum))
      (.impIntro (.absurd (.impElim (PRA.under _ no) (.logical (.premise .zero)))))
  refine translatedRun (inputBound hu) (inputBound hv) _ (instanceEnv h) yes ?_
  rw [inputCount]
  exact h.matrixHere

/-- Either slot may be the quantified number or any parameter.
There is no hypothesis that the slots are syntactically identical. -/
noncomputable def reflectDifferent (hu : u < k+1) (hv : v < k+1) :
    WithStop (onHistories boardMoves.legal)
      (Reflection.instanceAt k (universal (different u v))) := by
  have ok : (universal (different u v)).arity ≤ k := by
    simp only [universal,different,Signed.Formula.arity,Signed.Atom.arity,Signed.Term.arity]
    omega
  exact reflectInstance ok (closeDifferent hu hv)

end TimeTravelZF.ZFReduction
