import TimeTravelZF.CounterDisequality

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

namespace Strict
open Template
open Numerals (moveContext moveScript)
variable {m : Nat} {i j h r : Term n}

open Extension
variable {u v : Nat} {Γ : List Pattern}

def missing (slot : Nat) (lt : Bool) :=
  ((Pattern.value 0 1).conj ((Pattern.value slot 0).conj (Relation.rel lt 1 0).neg)).ex.ex

def compareAt (slot : Nat) (lt : Bool) (hu : u < m) (hv : v < m)
    (a : Pattern.value 0 u ∈ Γ) (b : Pattern.value slot v ∈ Γ)
    (h : (missing slot lt).neg ∈ Γ) (k : Derives m (Relation.rel lt u v :: Γ)) : Derives m Γ := by
  refine .instanceAt ((Pattern.value 0 1).conj
    ((Pattern.value slot 0).conj (Relation.rel lt 1 0).neg)).ex u hu h ?_
  let B := (Pattern.value 0 (u+1)).conj ((Pattern.value slot 0).conj (Relation.rel lt (u+1) 0).neg)
  refine .instanceAt B v hv (by cases lt <;> exact .head _) ?_
  refine .split (.value 0 u) ((Pattern.value slot v).conj (Relation.rel lt u v).neg)
    (by cases lt <;> exact .head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ a))) (.head _)
  · refine .split (.value slot v) (Relation.rel lt u v).neg (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ b)))) (.head _)
    · refine .doubleNeg (Relation.rel lt u v) (.head _) (weaken k (keep ?_ _))
      exact fun _ e => .tail _ (.tail _ (.tail _ (.tail _ e)))

def up (slot : Nat) := ((Pattern.value 0 1).conj
  (((Pattern.value slot 0).conj (successor 0 1)).ex.conj (Pattern.mem 1 0).neg)).ex.ex

/-- A predecessor is either the left numeral itself, or already contains it. -/
def enter (lt : Bool) :
    Derives 3 [Relation.rel lt 2 0,successor 0 1,(Pattern.mem 2 1).neg] := by
  refine .instanceAt (Extension.law 1 2).neg 2 (by decide) (.tail _ (.head _)) ?_
  let D := ((Pattern.mem 2 0).neg.conj (Pattern.eq 2 0).neg).neg
  refine .doubleNeg ((implies (.mem 2 1) D).conj (implies D (.mem 2 1))) (.head _) ?_
  refine .unpack (implies (.mem 2 1) D) (implies D (.mem 2 1)) (.head _) ?_
  refine .split D (Pattern.mem 2 1).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.mem 2 0).neg.conj (Pattern.eq 2 0).neg) (.head _) ?_
    refine .unpack (Pattern.mem 2 0).neg (Pattern.eq 2 0).neg (.head _) ?_
    cases lt
    · exact .clash (.eq 2 0) (by simp [Relation.rel]) (.tail _ (.head _))
    · exact .clash (.mem 2 0) (by simp [Relation.rel]) (.head _)
  · exact .clash (Pattern.mem 2 1).neg (by simp) (.head _)

def advance (slot : Nat) (lt : Bool) :
    Derives 0 [(missing slot lt).neg,up slot] := by
  refine .witness _ (.tail _ (.head _)) (.witness _ (.head _) ?_)
  refine .unpack (.value 0 1)
    (((Pattern.value slot 0).conj (successor 0 1)).ex.conj (Pattern.mem 1 0).neg) (.head _) ?_
  refine .unpack ((Pattern.value slot 0).conj (successor 0 1)).ex (Pattern.mem 1 0).neg
    (.tail _ (.head _)) ?_
  refine .witness _ (.head _) ?_
  refine .unpack (.value slot 0) (successor 0 1) (.head _) ?_
  refine compareAt (u := 2) (v := 0) slot lt (by decide) (by decide)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _) ?_ ?_
  · cases lt <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · apply weaken (enter lt)
    simp only [List.cons_subset,List.nil_subset,List.mem_cons,List.map_cons,true_or,and_true,or_true,true_and]
    right; right; right; right; right; left; rfl

def finish (hu : u < m) (hv : v < m) :
    Derives m [(missing 1 true).neg,.value 0 u,.value 1 v,(Pattern.mem u v).neg] :=
  compareAt 1 true hu hv (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.head _)
    (.clash (.mem u v) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

end Strict

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
