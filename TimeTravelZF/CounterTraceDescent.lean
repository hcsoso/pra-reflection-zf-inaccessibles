import TimeTravelZF.CounterTraceStep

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


namespace Trace

def predecessor (mul : Bool) (x y z : Nat) :=
  ((loose mul (x+1) (y+1) 0).conj (operation mul (x+1) 0 (z+1))).ex

def report (mul : Bool) :
    Derives 6 [entry 1 4 0,.mem 4 3,successor 4 3,functional 1 3,begins mul 1 5,
      entry 1 3 2,advances mul 1 5 3,(predecessor mul 5 4 2).neg] := by
  refine .instanceAt ((loose mul 6 5 0).conj (operation mul 6 0 3)) 0 (by decide)
    (by simp [predecessor]) ?_
  refine .split (loose mul 5 4 0) (operation mul 5 0 2) (by cases mul <;> exact .head _) ?_ ?_
  · exact weaken (reuse mul) (by simp [List.cons_subset])
  · exact weaken (lastUpdate mul) (by simp [List.cons_subset])

def atPredecessor (mul : Bool) :
    Derives 5 [successor 3 2,functional 0 2,base mul 3,entry 0 2 1,advance mul 3 1,
      (predecessor mul 4 3 1).neg] := by
  refine .cut (.mem 3 2) (by decide) ?_ ?_
  · refine useFunctional (i := 3) (j := 2) (f := 0) (by decide)
      (.tail _ (.tail _ (.head _))) (.head _) ?_
    refine .witness ((entry 1 4 0).conj (unique 1 4 0)) (.head _) ?_
    refine .unpack (entry 1 4 0) (unique 1 4 0) (.head _) ?_
    exact weaken (report mul) (by cases mul <;> decide)
  · exact endpointIn (u := 3) (v := 2) (by decide) (.tail _ (.head _)) (.head _)

/-- Slots 0,1,2,3 are z,Y,y,x. From a trace ending at Y and Y = S(y)
we recover an intermediate value v, a trace up to y and one operation
taking v to z. For multiplication that operation is Add(v,x,z). -/
def looseStep (mul : Bool) :
    Derives 4 [loose mul 3 1 0,successor 2 1,(predecessor mul 3 2 0).neg] := by
  refine .witness _ (.head _) ?_
  refine .unpack (functional 0 2) (tail mul 3 1 0) (.head _) ?_
  refine .unpack (base mul 3) ((entry 0 2 1).conj (advance mul 3 1)) (.tail _ (.head _)) ?_
  refine .unpack (entry 0 2 1) (advance mul 3 1) (.tail _ (.head _)) ?_
  exact weaken (atPredecessor mul) (by cases mul <;> decide)

def exactStepValue (mul : Bool) :
    Derives 4 [exactTrace mul 3 1 0,successor 2 1,(predecessor mul 3 2 0).neg] := by
  refine .cut (loose mul 3 1 0) (by cases mul <;> decide) ?_ ?_
  · exact weaken (looseStep mul) (by simp [List.cons_subset])
  · exact forget (A := coverage 0 2) (B := functional 0 2) (C := tail mul 3 1 0)
      (.tail _ (.head _)) (.head _)

end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
