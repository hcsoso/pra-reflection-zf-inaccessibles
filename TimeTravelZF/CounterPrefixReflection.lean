import TimeTravelZF.CounterPrefixProof
set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

namespace Prefix
variable {n k : Nat} {δ : Signed.Formula}

theorem packOrder (xs : List (Term n)) :
    xs.foldl (fun b x => Term.binary .nodeCode x b) .zero = packedRev xs.reverse := by
  rw [← List.reverse_reverse xs,List.reverse_reverse xs.reverse]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,packedRev,ih]
    rfl

theorem rootChecked (k : Nat) (A : Signed.Formula) :
    Reflection.premiseAt k A = checked (Reflection.variables k).reverse A (.var 0) := by
  change Formula.eq (.binary checkZF (.var 0)
    (.binary .conclusionAt (.numeral A.code)
      ((Reflection.variables k).foldl (fun b x => Term.binary .nodeCode x b) .zero))) .one = _
  rw [packOrder]
  rfl

/-- All proof and parameter variables are bound inside the object
deduction. The reduction makes no semantic assumption on ZF. -/
def fromConsistency (r : Nat) (h : Graph.Bounded.Matrix δ) (ok : (all r δ).arity ≤ k) :
    Proof [] (.imp replayData.consistency (Reflection.instanceAt k (all r δ))) := by
  refine .impIntro (PiOne.bindParams replayData k (Reflection.matrixAt k (all r δ))
    (.allIntro ?_))
  simp only [List.map_cons,List.map_nil,PiOne.liftCon]
  refine .impIntro ?_
  rw [rootChecked]
  have sub := prove h r (Reflection.variables k).reverse [] (.var 0)
    (by simpa only [List.length_reverse,Reflection.variables,List.length_ofFn,List.length_nil,
      Nat.zero_add] using ok)
  simp only [List.reverse_nil,List.nil_append,List.reverse_reverse,List.length_nil,Nat.zero_add] at sub
  exact sub

end Prefix

/-- Reflection for every fixed finite universal prefix over a bounded
arithmetic matrix, including the empty prefix and zero parameters. -/
noncomputable def reflectPiOne {k : Nat} {δ : Signed.Formula}
    (r : Nat) (h : Graph.Bounded.Matrix δ) (ok : (Prefix.all r δ).arity ≤ k) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (Prefix.all r δ)) :=
  .mp (.pra (Prefix.fromConsistency r h ok)) consistency

end TimeTravelZF.ZFReduction
