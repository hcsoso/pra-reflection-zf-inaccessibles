import TimeTravelZF.CounterPolynomial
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
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

/-- The candidate is slot zero. Only the numeral labelling its
upper bound varies when the search goes down one step. -/
def belowAt (z : Nat) := ((Pattern.value 0 0).conj (.mem (z+1) 0)).ex
def base := ((Extension.empty 0).conj (.mem 1 0)).ex
def nextBound := ((Conflict.step 0).conj (.mem 1 0)).ex
def hit := Pattern.value 0 0

def impossible : Derives 1 [base] := by
  refine .witness _ (.head _) (.unpack (Extension.empty 0) (.mem 1 0) (.head _) ?_)
  refine .instanceAt (Pattern.mem 0 1).neg.neg 1 (by decide) (.head _) ?_
  refine .doubleNeg (Pattern.mem 1 0).neg (.head _) ?_
  exact .clash (.mem 1 0) (by decide) (.head _)

def same : Derives 3 [.eq 2 0,.value 0 0,(Pattern.value 0 2).neg] := by
  refine .cut (Pattern.value 0 0).neg (by decide) ?_ ?_
  · exact .clash (.value 0 0) (by decide) (.head _)
  · exact .replace 2 0 (Pattern.value 0 0).neg (by decide)
      (by decide) (by decide) (.head _)

def lower : Derives 3 [.mem 2 0,.value 0 0,(belowAt 2).neg] := by
  refine .instanceAt ((Pattern.value 0 0).conj (.mem 3 0)) 0 (by decide) (by decide) ?_
  refine .split (.value 0 0) (.mem 2 0) (.head _) ?_ ?_
  · exact .clash (.value 0 0) (by decide) (.head _)
  · exact .clash (.mem 2 0) (by decide) (.head _)

def alternatives :
    Derives 3 [.value 0 0,successor 0 1,.mem 2 1,(belowAt 2).neg,(Pattern.value 0 2).neg] := by
  refine allAt (A := Extension.law 1 2) (u := 2) (by decide) (by decide) ?_
  refine .unpack (implies (.mem 2 1) (index 2 0)) (implies (index 2 0) (.mem 2 1)) (.head _) ?_
  refine mp (A := .mem 2 1) (B := index 2 0) (.head _) (by decide) ?_
  refine .split (Pattern.mem 2 0).neg (Pattern.eq 2 0).neg (.head _) ?_ ?_
  · refine .doubleNeg (.mem 2 0) (.head _) ?_
    exact weaken lower (by simp [List.cons_subset])
  · refine .doubleNeg (.eq 2 0) (.head _) ?_
    exact weaken same (by simp [List.cons_subset])

def descend : Derives 1 [(belowAt 0).neg,hit.neg,nextBound] := by
  refine .witness _ (.tail _ (.tail _ (.head _))) ?_
  refine .unpack (Conflict.step 0) (.mem 1 0) (.head _) ?_
  refine .witness _ (.head _) (.unpack (.value 0 0) (successor 0 1) (.head _) ?_)
  exact weaken alternatives (by simp only [List.cons_subset,List.nil_subset,and_true]; decide)

end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
