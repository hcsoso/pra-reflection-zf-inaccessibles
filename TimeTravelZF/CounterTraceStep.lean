import TimeTravelZF.CounterRestriction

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

def begins (mul : Bool) (f x : Nat) :=
  ((Extension.empty 1).conj ((entry (f+2) 1 0).conj (start mul (x+2) 0))).ex.ex

/-- The existential graph witness for the shorter trace is still f,
now in slot one because slot zero holds its value at y. -/
def reuse (mul : Bool) :
    Derives 6 [begins mul 1 5,entry 1 4 0,functional 1 3,advances mul 1 5 3,
      successor 4 3,(loose mul 5 4 0).neg] := by
  refine .instanceAt ((functional 0 5).conj (tail mul 5 4 0)) 1 (by decide)
    (by simp [loose]) ?_
  refine .split (functional 1 4)
    ((begins mul 1 5).conj ((entry 1 4 0).conj (advances mul 1 5 4)))
    (by cases mul <;> exact .head _) ?_ ?_
  · exact weaken restrictFunctional (by simp [List.cons_subset])
  · refine .split (begins mul 1 5) ((entry 1 4 0).conj (advances mul 1 5 4)) (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
    · refine .split (entry 1 4 0) (advances mul 1 5 4) (.head _) ?_ ?_
      · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
      · exact weaken (restrictAdvance mul) (by simp [List.cons_subset])

def changeOutput (mul : Bool) :
    Derives 9 [.eq 1 0,.eq 5 0,operation mul 8 3 1,(operation mul 8 3 5).neg] := by
  refine .cut (operation mul 8 3 0) (by cases mul <;> decide) ?_ ?_
  · refine .cut (operation mul 8 3 0).neg (by cases mul <;> decide) ?_ ?_
    · exact .clash _ (.tail _ (.head _)) (.head _)
    · refine .replace 5 0 (operation mul 9 4 0).neg (by cases mul <;> decide)
        (.tail _ (.tail _ (.tail _ (.head _)))) ?_ ?_
      · cases mul <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      · cases mul <;> exact .head _
  · refine .replace 1 0 (operation mul 9 4 0) (by cases mul <;> decide) (.tail _ (.head _)) ?_ ?_
    · cases mul <;> exact .tail _ (.tail _ (.tail _ (.head _)))
    · cases mul <;> exact .head _

def sameOutput (mul : Bool) :
    Derives 8 [functional 3 5,entry 3 5 0,entry 3 5 4,operation mul 7 2 0,(operation mul 7 2 4).neg] := by
  refine endAssigned (y := 5) (by decide) (.head _) ?_
  refine .witness ((entry 4 6 0).conj (unique 4 6 0)) (.head _) ?_
  refine .unpack (entry 4 6 0) (unique 4 6 0) (.head _) ?_
  refine useUnique (f := 4) (u := 6) (v := 0) (z := 5) (by decide)
    (.tail _ (.head _)) (by cases mul <;> decide) ?_
  refine useUnique (f := 4) (u := 6) (v := 0) (z := 1) (by decide)
    (.tail _ (.tail _ (.head _))) (by cases mul <;> decide) ?_
  exact weaken (changeOutput mul) (by cases mul <;> decide)

def identifyNext (mul : Bool) :
    Derives 8 [successor 6 1,entry 3 1 0,operation mul 7 2 0,successor 6 5,
      entry 3 5 4,functional 3 5,(operation mul 7 2 4).neg] := by
  refine .cut (.eq 1 5) (by decide) ?_ ?_
  · refine .cut (entry 3 5 0) (by decide) ?_ ?_
    · exact weaken (sameOutput mul) (by simp [List.cons_subset])
    · exact .replace 1 5 (entry 4 0 1) (by decide) (.tail _ (.head _))
        (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · exact weaken (sameSuccessor (i := 1) (j := 5) (m := 8) (by decide) (by decide) 6)
      (by simp [List.cons_subset])

def readNext (mul : Bool) :
    Derives 6 [update mul 1 5 4 0,successor 4 3,entry 1 3 2,functional 1 3,
      (operation mul 5 0 2).neg] := by
  refine .witness _ (.head _) (.witness _ (.head _) ?_)
  refine .unpack (successor 6 1) ((entry 3 1 0).conj (operation mul 7 2 0)) (.head _) ?_
  refine .unpack (entry 3 1 0) (operation mul 7 2 0) (.tail _ (.head _)) ?_
  exact weaken (identifyNext mul) (by cases mul <;> decide)

def lastUpdate (mul : Bool) :
    Derives 6 [advances mul 1 5 3,.mem 4 3,entry 1 4 0,successor 4 3,entry 1 3 2,
      functional 1 3,(operation mul 5 0 2).neg] := by
  refine allAt (A := every (implies (.mem 1 5) (atIndex mul 3 7 1)))
    (u := 4) (by decide) (.head _) ?_
  refine allAt (A := implies (.mem 5 4) (atIndex mul 2 6 5)) (u := 0) (by decide)
    (by cases mul <;> exact .head _) ?_
  refine mp (A := .mem 4 3) (B := atIndex mul 1 5 4)
    (by cases mul <;> exact .head _) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine mp (A := entry 1 4 0) (B := update mul 1 5 4 0)
    (.head _) (by cases mul <;> decide) ?_
  exact weaken (readNext mul) (by simp [List.cons_subset])

end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
