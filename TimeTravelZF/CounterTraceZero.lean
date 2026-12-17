import TimeTravelZF.CounterTrace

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

def useUnique {f u v z : Nat} (hz : z < m) (h : unique f u v ∈ Γ)
    (a : entry f u z ∈ Γ) (sub : Derives m (.eq z v :: Γ)) : Derives m Γ := by
  refine allAt (A := implies (entry (f+1) (u+1) 0) (.eq 0 (v+1))) hz h ?_
  exact mp (A := entry f u z) (B := .eq z v) (.head _) (.tail _ a)
    (weaken sub (keep (fun _ e => .tail _ e) _))

def endAssigned {f y : Nat} (hy : y < m) (h : functional f y ∈ Γ)
    (sub : Derives m (assigned f y :: Γ)) : Derives m Γ := by
  refine allAt (A := implies (index 0 (y+1)) (assigned (f+1) 0)) hy h ?_
  refine .split (index y y) (assigned f y).neg (.head _) ?_ ?_
  · refine .doubleNeg ((Pattern.mem y y).neg.conj (Pattern.eq y y).neg) (.head _) ?_
    exact .unpack _ _ (.head _) (.refl y (.tail _ (.head _)))
  · refine .doubleNeg (assigned f y) (.head _) ?_
    exact weaken sub (keep (fun _ e => .tail _ (.tail _ e)) _)

/-- Slots after opening the functional witness are t, v, i, f, z, y, x.
Both the initial value v and the reported result z equal t. -/
def transferStart (mul : Bool) :
    Derives 7 [.eq 1 0,.eq 4 0,start mul 6 1,(start mul 6 4).neg] := by
  refine .cut (start mul 6 0) (by cases mul <;> decide) ?_ ?_
  · refine .cut (start mul 6 0).neg (by cases mul <;> decide) ?_ ?_
    · exact .clash _ (.tail _ (.head _)) (.head _)
    · refine .replace 4 0 (start mul 7 0).neg (by cases mul <;> decide)
        (.tail _ (.tail _ (.tail _ (.head _)))) ?_ ?_
      · cases mul <;> exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      · cases mul <;> exact .head _
  · refine .replace 1 0 (start mul 7 0) (by cases mul <;> decide) (.tail _ (.head _)) ?_ ?_
    · cases mul <;> exact .tail _ (.tail _ (.tail _ (.head _)))
    · cases mul <;> exact .head _

def singleValue (mul : Bool) :
    Derives 7 [unique 3 5 0,entry 3 5 1,entry 3 5 4,start mul 6 1,(start mul 6 4).neg] := by
  refine useUnique (z := 4) (by decide) (.head _) (.tail _ (.tail _ (.head _))) ?_
  refine useUnique (z := 1) (by decide) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) ?_
  exact weaken (transferStart mul) (by simp [List.cons_subset])

def terminal (mul : Bool) :
    Derives 6 [functional 2 4,entry 2 4 0,entry 2 4 3,start mul 5 0,(start mul 5 3).neg] := by
  refine endAssigned (y := 4) (by decide) (.head _) ?_
  refine .witness ((entry 3 5 0).conj (unique 3 5 0)) (.head _) ?_
  refine .unpack (entry 3 5 0) (unique 3 5 0) (.head _) ?_
  apply weaken (singleValue mul)
  cases mul <;> decide

/-- The graph's initial index and its final index are both empty. -/
def identify (mul : Bool) :
    Derives 6 [Extension.empty 1,Extension.empty 4,entry 2 1 0,entry 2 4 3,
      functional 2 4,start mul 5 0,(start mul 5 3).neg] := by
  refine .cut (.eq 1 4) (by decide) ?_ ?_
  · refine .cut (entry 2 4 0) (by decide) ?_ ?_
    · exact weaken (terminal mul) (by simp [List.cons_subset])
    · exact .replace 1 4 (entry 3 0 1) (by decide)
        (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (.head _)
  · exact weaken (zeroUnique (i := 1) (j := 4) (m := 6) (by decide) (by decide))
      (by simp [List.cons_subset])

def baseValue (mul : Bool) :
    Derives 4 [base mul 2,entry 0 2 1,functional 0 2,Extension.empty 2,(start mul 3 1).neg] := by
  refine .witness _ (.head _) (.witness _ (.head _) ?_)
  refine .unpack (Extension.empty 1) ((entry 2 1 0).conj (start mul 5 0)) (.head _) ?_
  refine .unpack (entry 2 1 0) (start mul 5 0) (.tail _ (.head _)) ?_
  apply weaken (identify mul)
  cases mul <;> decide

def looseZero (mul : Bool) :
    Derives 3 [loose mul 2 1 0,Extension.empty 1,(start mul 2 0).neg] := by
  refine .witness _ (.head _) ?_
  refine .unpack (functional 0 2) (tail mul 2 1 0) (.head _) ?_
  refine .unpack (base mul 2) ((entry 0 2 1).conj (advance mul 2 1)) (.tail _ (.head _)) ?_
  refine .unpack (entry 0 2 1) (advance mul 2 1) (.tail _ (.head _)) ?_
  apply weaken (baseValue mul)
  cases mul <;> decide

def exactZeroValue (mul : Bool) :
    Derives 3 [exactTrace mul 2 1 0,Extension.empty 1,(start mul 2 0).neg] := by
  refine .cut (loose mul 2 1 0) (by cases mul <;> decide) ?_ ?_
  · exact weaken (looseZero mul) (by simp [List.cons_subset])
  · exact forget (A := coverage 0 2) (B := functional 0 2) (C := tail mul 2 1 0)
      (.tail _ (.head _)) (.head _)

end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
