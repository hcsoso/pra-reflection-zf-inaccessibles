import TimeTravelZF.CounterEvaluation

set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Template

/-- A regression instance for the whole path from a denied equality
to reflection. Either occurrence can be the counterexample or any
of the number parameters. -/
def deniedSelf (i : Nat) : Signed.Formula :=
  .neg (.atom (.eq (.var i) (.var i)))

def sameBody (i : Nat) := Pattern.conj (.eq 1 (i+2))
  (.conj (.eq 0 (i+2)) (.eq 1 0))

def selfProof {m : Nat} {Γ : List Pattern} (i : Nat) (small : i < m) :
    Derives m ((Pattern.ofZF (ZF.Omega.atom (.eq (.var i) (.var i)))).neg :: Γ) := by
  refine .instanceAt (sameBody i).ex i small (List.Mem.head _) ?_
  let B := Pattern.conj (.eq (i+1) (i+1)) (.conj (.eq 0 (i+1)) (.eq (i+1) 0))
  refine .instanceAt B i small (List.Mem.head _) ?_
  refine .split (.eq i i) (.conj (.eq i i) (.eq i i)) (List.Mem.head _) ?_ ?_
  · exact .refl i (List.Mem.head _)
  · refine .split (.eq i i) (.eq i i) (List.Mem.head _) ?_ ?_
    · exact .refl i (List.Mem.head _)
    · exact .refl i (List.Mem.head _)

def selfDerivation (k i : Nat) (hi : i < k+1) :
    Derives (k+2) (evaluationContext k (deniedSelf i)) :=
  selfProof i (by omega)

noncomputable def reflectDeniedSelf (k i : Nat) (hi : i < k+1) :
    WithStop (onHistories boardMoves.legal)
      (Reflection.instanceAt k (universal (deniedSelf i))) := by
  have ok : (universal (deniedSelf i)).arity ≤ k := by
    simp only [universal,deniedSelf,Signed.Formula.arity,Signed.Atom.arity,Signed.Term.arity]
    omega
  exact reflectEvaluation ok ((selfDerivation k i hi).compile _ _)

end TimeTravelZF.ZFReduction
