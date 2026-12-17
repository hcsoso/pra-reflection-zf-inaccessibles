import TimeTravelZF.CounterTarget
import TimeTravelZF.CounterTuple

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan

variable {n k : Nat} {δ : Signed.Formula}

private theorem raiseNum (i : Nat) :
    (Term.numeral (n := n) i).rename Fin.succ = Term.numeral i := by
  induction i with
  | zero => exact Term.rename_zero _
  | succ i ih => rw [Term.numeral, Term.rename_unary, ih]; rfl

private theorem raisePacked (xs : List (Term n)) :
    (xs.foldl (fun b x => Term.binary .nodeCode x b) .zero).rename Fin.succ =
      packedRev (xs.reverse.map (Term.rename Fin.succ)) := by
  rw [← List.reverse_reverse xs, List.reverse_reverse xs.reverse]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact Term.rename_zero _
  | cons x ys ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Term.rename_binary, List.map_cons, packedRev, ih]
    rfl

def parameters (k : Nat) : List (Term (k+2)) :=
  (Reflection.variables k).reverse.map (Term.rename Fin.succ)

theorem parameters_length (k : Nat) : (parameters k).length = k := by
  simp [parameters, Reflection.variables]

def translated (k : Nat) (δ : Signed.Formula) : Term (k+2) :=
  matrixCode k (universal δ)

def targetShape (k : Nat) (δ : Signed.Formula) (ok : (universal δ).arity ≤ k) :
    Proof (assumptions k δ) (.eq (tupleTarget k δ)
      (block omegaCode (bindRev (translated k δ) (parameters k)))) := by
  have h := targetEq (Δ := assumptions k δ) (universal δ) (parameters k)
    (by rw [parameters_length]; exact ok)
  rw [parameters_length] at h
  simp only [tupleTarget, Term.rename_binary, raiseNum, raisePacked]
  exact h

def initialContext (k : Nat) (δ : Signed.Formula) :=
  push (tupleTarget k δ) .zero

def matrixFocus (k : Nat) (δ : Signed.Formula) :=
  opened (translated k δ) (parameters k) (initialContext k δ)

def initialReady (ok : (universal δ).arity ≤ k) :
    Ready (assumptions k δ) ⟨.zero, initialContext k δ,
      block omegaCode (bindRev (translated k δ) (parameters k))⟩ := by
  have scope := Proof.conjLeft (proofEnd _ _ (checkTuple k δ))
  exact ⟨scopeCons scope (nilScope _),
    (mapTwo .contextMember (.refl _) (targetShape k δ ok).symmEq).eqTrans (presentHead _ _)⟩

/-- The remaining script starts at the matrix, with the original
proof still waiting on the stack. -/
def AtMatrix (k : Nat) (δ : Signed.Formula) (q t : Term (k+2)) :=
  Ready (assumptions k δ) (matrixFocus k δ) →
  Proof (assumptions k δ) (closing (matrixFocus k δ) q (pending (.var 1) (tupleTarget k δ)) t)

def leftOfMatrix {q t : Term (k+2)} (ok : (universal δ).arity ≤ k) (sub : AtMatrix k δ q t) :
    LeftRun (assumptions k δ) (tupleTarget k δ) (.var 1)
      (openingScript (translated k δ) q (parameters k)) (openingLength t (parameters k)) := by
  have h := openSentence (q := q) (t := t) (b := pending (.var 1) (tupleTarget k δ))
    (parameters k) (initialReady ok) sub
  exact ⟨.conjLeft h, .conjRight h⟩

noncomputable def reflectMatrix {q t : Term (k+2)}
    (ok : (universal δ).arity ≤ k) (sub : AtMatrix k δ q t) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (universal δ)) :=
  reflectLeft (leftOfMatrix ok sub)

end TimeTravelZF.ZFReduction
