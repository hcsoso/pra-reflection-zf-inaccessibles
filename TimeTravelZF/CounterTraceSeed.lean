import TimeTravelZF.CounterSingleton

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

namespace Decode
open Strict.Cycle (pair sides spec)
variable {u v f z k r l h : Nat}

def vacuous (mul : Bool) : Derives 5 [Extension.empty 3,(advances mul 0 4 3).neg] := by
  refine counterexample (A := every (implies (.mem 1 5) (atIndex mul 2 6 1))) (.tail _ (.head _)) ?_
  refine counterexample (.head _) ?_
  refine denyImp (.head _) ?_
  refine allAt (A := (Pattern.mem 0 6).neg) (u := 1) (by decide)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  exact .clash (.mem 1 5) (.tail _ (.head _)) (.head _)

def initialEntry (mul : Bool) :
    Derives 5 [Extension.empty 3,entry 0 3 2,start mul 4 2,(begins mul 0 4).neg] := by
  refine .instanceAt ((Extension.empty 1).conj
    ((entry 2 1 0).conj (start mul 6 0))).ex 3 (by decide) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine .instanceAt ((Extension.empty 4).conj ((entry 1 4 0).conj (start mul 5 0)))
    2 (by decide) (by cases mul <;> exact .head _) ?_
  refine .split (Extension.empty 3) ((entry 0 3 2).conj (start mul 4 2))
    (by cases mul <;> exact .head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · refine .split _ _ (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (.head _)

/-- In the context f,p,z,y,x the graph f contains just the ordered
pair p of the empty index y and the requested start value z. -/
def onePoint (mul : Bool) :
    Derives 5 [pair 0 1 1,ordered 3 2 1,Extension.empty 3,start mul 4 2,
      (exactTrace mul 4 3 2).neg] := by
  refine .instanceAt (((coverage 0 4).conj (functional 0 4)).conj (tail mul 4 3 2)) 0
    (by decide) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
  refine .split ((coverage 0 3).conj (functional 0 3))
    ((begins mul 0 4).conj ((entry 0 3 2).conj (advances mul 0 4 3)))
    (by cases mul <;> exact .head _) ?_ ?_
  · refine .split _ _ (.head _) ?_ ?_
    · exact coverSingle (r := 1) (v := 2) (i := 3) (f := 0)
        (by decide) (by decide) (by decide) (by decide)
        (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
    · exact singleGraph (r := 1) (v := 2) (i := 3) (f := 0)
        (by decide) (by decide) (by decide) (by decide)
        (.tail _ (.tail _ (.tail _ (.head _)))) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
  · refine Fact.use (A := entry 0 3 2) ?_ ?_
    · exact makeEntry (r := 1) (by decide) (by decide) (by decide) (by decide)
        (.tail _ (.tail _ (.tail _ (.head _))))
        (first (j := 1) (by decide) (by decide) (.tail _ (.tail _ (.head _))))
    refine .split _ _ (.tail _ (.head _)) ?_ ?_
    · exact weaken (initialEntry mul) (by simp [List.cons_subset])
    · refine .split _ _ (.head _) ?_ ?_
      · exact .clash _ (.tail _ (.tail _ (.head _))) (.head _)
      · exact weaken (vacuous mul) (by simp [List.cons_subset])

/-- Exact graph existence at zero uses Pairing three times for the
ordered pair and once more to form its singleton. -/
def exactZero (mul : Bool) :
    Derives 3 [Extension.empty 1,start mul 2 0,(exactTrace mul 2 1 0).neg] := by
  refine withOrdered (i := 1) (v := 0) (by decide) (by decide) ?_
  refine withPair (i := 0) (j := 0) (by decide) (by decide) ?_
  cases mul
  · exact onePoint false
  · exact onePoint true

end Decode
end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
