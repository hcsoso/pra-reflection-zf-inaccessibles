import TimeTravelZF.CounterApply

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals

variable {n k : Nat} {δ : Signed.Formula}

theorem body_eq (a : Term n) (xs : List (Term n)) (d g : Term n) :
    (atBody a xs d g).body = a := by
  induction xs generalizing d g with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem matrix_eq (k : Nat) (δ : Signed.Formula) :
    (matrixFocus k δ).body = translated k δ := body_eq _ _ _ _

def matrixOmega (k : Nat) (δ : Signed.Formula) :
    Proof (assumptions k δ) (present (matrixFocus k δ).context (omegaAt k)) := by
  have h := openedOmega (Δ := assumptions k δ) (translated k δ) (parameters k) (initialContext k δ)
  rw [parameters_length] at h
  exact h

def actual (k : Nat) (δ : Signed.Formula) :=
  proofContext k δ (.var 0) (matrixFocus k δ).context

def suspension (k : Nat) (δ : Signed.Formula) :=
  below k (.var 0) (matrixFocus k δ).depth (matrixFocus k δ).context
    (pending (.var 1) (tupleTarget k δ))

/-- The scope, positive arithmetic matrix and counterexample numeral
are available together in the same set-theoretic context. -/
structure Instance (k : Nat) (δ : Signed.Formula) where
  scope : Proof (assumptions k δ) (inScope (.unary .succ (matrixFocus k δ).depth) (actual k δ))
  matrixHere : Proof (assumptions k δ) (present (actual k δ) (matrix k δ))
  numeral : Proof (assumptions k δ) (present (actual k δ) (num (.var 0)))
  member : Proof (assumptions k δ) (present (actual k δ) (memAt (.numeral k)))

def instanceReady (h : Proof (assumptions k δ)
    (inScope (.unary .succ (matrixFocus k δ).depth) (actual k δ))) : Instance k δ where
  scope := h
  matrixHere := presentHead _ _
  numeral := presentTail _ (presentTail _ (presentTail _ (presentTail _ (presentHead _ _))))
  member := presentTail _ (presentTail _ (presentTail _ (presentHead _ _)))

def AtInstance (k : Nat) (δ : Signed.Formula) (q t : Term (k+2)) :=
  Instance k δ → Proof (assumptions k δ) (segment q (.unary .succ (matrixFocus k δ).depth)
    (actual k δ) (suspension k δ) t)

def matrixOfInstance {q t : Term (k+2)} (ok : (universal δ).arity ≤ k)
    (sub : AtInstance k δ q t) :
    AtMatrix k δ (combined k δ (.var 0) q) (combinedLength (.var 0) t) := by
  intro h
  have mem := h.mem
  rw [matrix_eq] at mem
  exact atCounterexample ok h.scope (matrixOmega k δ) mem (fun sc => sub (instanceReady sc))

noncomputable def reflectInstance {q t : Term (k+2)}
    (ok : (universal δ).arity ≤ k) (sub : AtInstance k δ q t) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) :=
  reflectMatrix ok (matrixOfInstance ok sub)

end TimeTravelZF.ZFReduction
