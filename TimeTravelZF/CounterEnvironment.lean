import TimeTravelZF.CounterValues

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals

variable {k : Nat} {δ : Signed.Formula}

def inputs (k : Nat) := NumberTerms.under (Reflection.variables k)

theorem inputOrder (k : Nat) : inputs k = .var 0 :: (parameters k).reverse := by
  simp only [inputs, NumberTerms.under, parameters, ← List.map_reverse, List.reverse_reverse]

theorem inputCount (k : Nat) : (inputs k).length = k+1 := by
  rw [inputOrder,List.length_cons,List.length_reverse,parameters_length]

def boundValues (k : Nat) (δ : Signed.Formula) :
    Values (assumptions k δ) (actual k δ) (inputs k) := by
  rw [inputOrder]
  have old := openingValues (Δ := assumptions k δ) (translated k δ)
    (parameters k) (initialContext k δ)
  have before : Values (assumptions k δ) (prepared k (matrixFocus k δ).context)
      (parameters k).reverse :=
    addHead _ (addHead _ (addHead _ (addHead _ old)))
  have new : Values (assumptions k δ) (introContext k (.var 0) (prepared k (matrixFocus k δ).context))
      (.var 0 :: (parameters k).reverse) :=
    introduce (addHead _ before) (presentTail _ (presentHead _ _))
  exact addHead _ (addHead _ (addHead _ new))

theorem depthAt (n : Nat) (a : Term n) (xs : List (Term n)) (j : Nat) (g : Term n) :
    (atBody a xs (.numeral j) g).depth = .numeral (j + xs.length) := by
  induction xs generalizing j g with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,show j + (xs.length + 1) = j + 1 + xs.length by omega]
    exact ih (j+1) _

theorem matrixDepth (k : Nat) (δ : Signed.Formula) :
    (matrixFocus k δ).depth = .numeral (k+1) := by
  have h := depthAt _ (translated k δ) (parameters k) 1
    (inside omegaCode (bindRev (translated k δ) (parameters k)) (initialContext k δ))
  rw [parameters_length,Nat.add_comm 1 k] at h
  exact h

def falseInstance (k : Nat) (δ : Signed.Formula) :
    Proof (assumptions k δ) (NumberTerms.formula (inputs k) δ).neg :=
  .logical (.premise .zero)

end TimeTravelZF.ZFReduction
