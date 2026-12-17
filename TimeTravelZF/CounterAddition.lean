import TimeTravelZF.CounterBinary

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

namespace Graph
open Extension
variable {B : Pattern} {m i j : Nat}


namespace Binary
open Graph.Trace
variable {X Y Z u v r : Nat}

def following (i x : Nat) := ((Pattern.value i 0).conj (successor 0 (x+1))).ex
def baseCase (mul up : Bool) :=
  toward mul up (.value 0 2) (Extension.empty 1)
    (if mul then Extension.empty 0 else .value 0 0)

def initialDown (mul : Bool) : Derives 0 [baseCase mul false] := by
  refine rejectThree (A := .value 0 2) (B := Extension.empty 1) (C := loose mul 2 1 0)
    (D := if mul then Extension.empty 0 else .value 0 0) (.head _) ?_
  refine .cut (start mul 2 0) (by cases mul <;> decide) ?_ ?_
  · cases mul
    · refine .cut (Pattern.value 0 2).neg (by decide) ?_ ?_
      · exact .clash _ (.tail _ (.tail _ (.head _))) (.head _)
      · exact .replace 0 2 (Pattern.value 0 0).neg (by decide) (.tail _ (.head _))
          (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    · exact .clash (Extension.empty 0) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact weaken (looseZero mul) (by simp [List.cons_subset])

def initialMul : Derives 0 [baseCase true true] := by
  refine rejectThree (A := .value 0 2) (B := Extension.empty 1)
    (C := Extension.empty 0) (D := exactTrace true 2 1 0) (.head _) ?_
  exact weaken (Decode.exactZero true) (by simp [Graph.Trace.start])

def initialAdd : Derives 0 [Conflict.prev.neg,baseCase false true] := by
  refine openThree (A := .value 0 2) (B := Extension.empty 1) (C := .value 0 0)
    (D := exactTrace false 2 1 0) (.tail _ (.head _)) ?_
  refine .cut (.eq 0 2) (by decide) ?_ ?_
  · exact weaken (Decode.exactZero false) (by simp [List.cons_subset,Graph.Trace.start])
  · refine Conflict.agree (u := 0) (v := 2) (by decide) (by decide)
      (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.head _))
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
    exact .clash _ (.head _) (.tail _ (.head _))

def advanceAdd (up : Bool) := toward false up (.value 0 2) (following 1 1) (following 2 0)

/-- Predecessor witnesses v,y are at 0,1. The new output and index
are at 2,3. The left operand remains at slot 4. -/
def addUpAt : Derives 5 [.value 0 4,.value 1 1,.value 2 0,successor 1 3,successor 0 2,
    (bad false true 0 1 2).neg,(exactTrace false 4 3 2).neg] := by
  refine applyUp (i := 0) (j := 1) (r := 2) (X := 4) (Y := 1) (Z := 0)
    false (by decide) (by decide) (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
  exact weaken (Reindex.stepUp (X := 4) (y := 1) (Y := 3) (Z := 2) (v := 0) (m := 5)
    false (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp [List.cons_subset,operation])

def addUp : Derives 0 [(bad false true 0 1 2).neg,advanceAdd true] := by
  refine openThree (A := .value 0 2) (B := following 1 1) (C := following 2 0)
    (D := exactTrace false 2 1 0) (.tail _ (.head _)) ?_
  refine .witness ((Pattern.value 1 0).conj (successor 0 2)) (.tail _ (.head _)) ?_
  refine .witness ((Pattern.value 2 0).conj (successor 0 2))
    (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine .unpack (.value 2 0) (successor 0 2) (.head _) ?_
  refine .unpack (.value 1 1) (successor 1 3) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  exact weaken addUpAt (by decide)

def addDownAt : Derives 5 [.value 0 4,.value 1 1,loose false 4 1 0,successor 0 2,
    (bad false false 0 1 2).neg,(following 2 2).neg] := by
  refine applyDown (i := 0) (j := 1) (r := 2) (X := 4) (Y := 1) (Z := 0)
    false (by decide) (by decide) (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  refine .instanceAt ((Pattern.value 2 0).conj (successor 0 3)) 0 (by decide)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) ?_
  refine .split (.value 2 0) (successor 0 2) (.head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.head _))) (.head _)
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)

def addDown : Derives 0 [(bad false false 0 1 2).neg,advanceAdd false] := by
  refine openThree (A := .value 0 2) (B := following 1 1) (C := loose false 2 1 0)
    (D := following 2 0) (.tail _ (.head _)) ?_
  refine .witness ((Pattern.value 1 0).conj (successor 0 2)) (.tail _ (.head _)) ?_
  refine .unpack (.value 1 0) (successor 0 2) (.head _) ?_
  refine .cut (Graph.Trace.predecessor false 3 0 1) (by decide) ?_ ?_
  · refine .witness _ (.head _) ?_
    refine .unpack (loose false 4 1 0) (successor 0 2) (.head _) ?_
    exact weaken addDownAt (by decide)
  · exact weaken (Reindex.stepDown (X := 3) (y := 0) (Y := 2) (Z := 1) (m := 4)
      false (by decide) (by decide) (by decide) (by decide)) (by decide)

end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
