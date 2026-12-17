import TimeTravelZF.CounterAddition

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

/-- Labels 0,1,2,3 denote x, the old index, the old product and
the new product. In the step trace the addition has operands 2,0. -/
def advanceMul (up : Bool) := toward true up (.value 0 2) (following 1 1) (.value 3 0)
def extra (up : Bool) := (bad false up 2 0 3).neg

def mulDownAt : Derives 5 [.value 0 4,.value 1 1,loose true 4 1 0,operation true 4 0 2,
    (bad true false 0 1 2).neg,extra false,(Pattern.value 3 2).neg] := by
  refine applyDown (i := 0) (j := 1) (r := 2) (X := 4) (Y := 1) (Z := 0)
    true (by decide) (by decide) (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  refine .cut (loose false 0 4 2) (by decide) ?_ ?_
  · refine applyDown (i := 2) (j := 0) (r := 3) (X := 0) (Y := 4) (Z := 2)
      false (by decide) (by decide) (by decide) (.tail _ (.head _))
      (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) ?_
    exact .clash _ (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  · exact forget (A := coverage 0 5) (B := functional 0 5) (C := tail false 0 4 2)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)

def mulDown : Derives 0 [(bad true false 0 1 2).neg,extra false,advanceMul false] := by
  refine openThree (A := .value 0 2) (B := following 1 1) (C := loose true 2 1 0)
    (D := .value 3 0) (.tail _ (.tail _ (.head _))) ?_
  refine .witness ((Pattern.value 1 0).conj (successor 0 2)) (.tail _ (.head _)) ?_
  refine .unpack (.value 1 0) (successor 0 2) (.head _) ?_
  refine .cut (Graph.Trace.predecessor true 3 0 1) (by decide) ?_ ?_
  · refine .witness _ (.head _) ?_
    refine .unpack (loose true 4 1 0) (operation true 4 0 2) (.head _) ?_
    exact weaken mulDownAt (by decide)
  · exact weaken (Reindex.stepDown (X := 3) (y := 0) (Y := 2) (Z := 1) (m := 4)
      true (by decide) (by decide) (by decide) (by decide)) (by decide)

def mulUpAt : Derives 5 [.value 0 4,.value 1 1,.value 2 0,.value 3 2,successor 1 3,
    (bad true true 0 1 2).neg,extra true,(exactTrace true 4 3 2).neg] := by
  refine applyUp (i := 0) (j := 1) (r := 2) (X := 4) (Y := 1) (Z := 0)
    true (by decide) (by decide) (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
  refine applyUp (i := 2) (j := 0) (r := 3) (X := 0) (Y := 4) (Z := 2)
    false (by decide) (by decide) (by decide) (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) ?_
  exact weaken (Reindex.stepUp (X := 4) (y := 1) (Y := 3) (Z := 2) (v := 0) (m := 5)
    true (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- To build a graph we also need a representative of the old product.
The premise here is the ordinary existential numeral statement. -/
def mulUp : Derives 0 [(bad true true 0 1 2).neg,extra true,
    (Pattern.value 2 0).ex,advanceMul true] := by
  refine openThree (A := .value 0 2) (B := following 1 1) (C := .value 3 0)
    (D := exactTrace true 2 1 0) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine .witness ((Pattern.value 1 0).conj (successor 0 2)) (.tail _ (.head _)) ?_
  refine .unpack (.value 1 0) (successor 0 2) (.head _) ?_
  refine .witness (.value 2 0) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) ?_
  exact weaken mulUpAt (by decide)

end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
