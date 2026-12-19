import TimeTravelZF.BoundaryTIStop
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchComplete
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

/-- Interpret a finite stopping proof in the stronger arithmetic
scheme, replacing each schedule axiom by its own prefix family. -/
def liftStop {A : Formula 0} (d : WithStop (game k) A) :
    HistoryInduction.Proof (language k) [] A :=
  match d with
  | .pra proof => .arithmetic proof
  | .instanceFor f => Schedule.terminate k f
  | .mp l r => .mp (liftStop l) (liftStop r)

def consistency (k : Nat) : HistoryInduction.Proof (language k) [] (Theory.consistency k) :=
  liftStop (Finitary.consistency k)

open Script Script.Counter Script.Counter.Numerals Script.Counter.Evaluation PiOne

def universal (k : Nat) {δ : Signed.Formula} {m : Nat} (r : Nat)
    (bounded : Graph.Bounded.Matrix δ) (ok : (ZFReduction.Prefix.all r δ).arity ≤ m) :
    HistoryInduction.Proof (language k) [] (Theory.reflection k m (ZFReduction.Prefix.all r δ)) :=
  liftStop (Finitary.universal k r bounded ok)

end TimeTravelZF.Inaccessible.Induction
