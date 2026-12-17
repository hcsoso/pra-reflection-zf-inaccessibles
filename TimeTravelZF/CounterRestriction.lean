import TimeTravelZF.CounterTraceZero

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

variable {u v f : Nat}

/-- A denied universal admits a counterexample in the lifted context. -/
def counterexample (h : (every A).neg ∈ Γ)
    (s : Derives (m+1) (A.neg :: Γ.map Pattern.lift)) : Derives m Γ := by
  refine .doubleNeg A.neg.ex h ?_
  refine .witness _ (.head _) ?_
  exact weaken s (keep (fun _ e => .tail _ e) _)

def denyImp (h : (implies A B).neg ∈ Γ)
    (s : Derives m (A :: B.neg :: Γ)) : Derives m Γ := by
  refine .doubleNeg (A.conj B.neg) h ?_
  refine .unpack _ _ (.head _) ?_
  exact weaken s (keep (keep (fun _ e => .tail _ e) _) _)

def indexFrom (h : Pattern.mem i j ∈ Γ) (bad : (index i j).neg ∈ Γ) : Derives m Γ := by
  refine .doubleNeg ((Pattern.mem i j).neg.conj (Pattern.eq i j).neg) bad ?_
  refine .unpack _ _ (.head _) ?_
  exact .clash _ (.tail _ (.tail _ (.tail _ h))) (.head _)

def insideSucc (hi : i < m) (s : successor u v ∈ Γ) (a : index i u ∈ Γ)
    (bad : (Pattern.mem i v).neg ∈ Γ) : Derives m Γ := by
  refine allAt (A := Extension.law (u+1) (v+1)) hi s ?_
  refine .unpack (implies (.mem i v) (index i u)) (implies (index i u) (.mem i v)) (.head _) ?_
  refine mp (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ a))) ?_
  exact .clash _ (.head _) (.tail _ (.tail _ (.tail _ (.tail _ bad))))

def endpointIn (hu : u < m) (s : successor u v ∈ Γ) (bad : (Pattern.mem u v).neg ∈ Γ) :
    Derives m Γ := by
  refine allAt (A := Extension.law (u+1) (v+1)) hu s ?_
  refine .unpack (implies (.mem u v) (index u u)) (implies (index u u) (.mem u v)) (.head _) ?_
  refine .split (index u u) (Pattern.mem u v).neg (.tail _ (.head _)) ?_ ?_
  · refine .doubleNeg ((Pattern.mem u u).neg.conj (Pattern.eq u u).neg) (.head _) ?_
    exact .unpack _ _ (.head _) (.refl u (.tail _ (.head _)))
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ bad)))) (.head _)

def useFunctional (hi : i < m) (h : functional f j ∈ Γ) (a : Pattern.mem i j ∈ Γ)
    (s : Derives m (assigned f i :: Γ)) : Derives m Γ := by
  refine allAt (A := implies (index 0 (j+1)) (assigned (f+1) 0)) hi h ?_
  refine .split (index i j) (assigned f i).neg (.head _) ?_ ?_
  · exact indexFrom (.tail _ (.tail _ a)) (.head _)
  · refine .doubleNeg (assigned f i) (.head _) ?_
    exact weaken s (keep (fun _ e => .tail _ (.tail _ e)) _)

def restrictFunctional :
    Derives 6 [successor 4 3,functional 1 3,(functional 1 4).neg] := by
  refine counterexample (A := implies (index 0 5) (assigned 2 0)) (.tail _ (.tail _ (.head _))) ?_
  refine denyImp (.head _) ?_
  refine .cut (.mem 0 4) (by decide) ?_ ?_
  · refine useFunctional (f := 2) (j := 4) (i := 0) (by decide) (by decide) (.head _) ?_
    exact .clash (assigned 2 0) (.head _) (by decide)
  · exact insideSucc (i := 0) (u := 5) (v := 4) (by decide) (by decide) (by decide) (.head _)

def update (mul : Bool) (f x i v : Nat) :=
  ((successor (i+2) 1).conj ((entry (f+2) 1 0).conj (operation mul (x+2) (v+2) 0))).ex.ex

def atIndex (mul : Bool) (f x i : Nat) :=
  implies (entry f i 0) (update mul f x i 0)

def advances (mul : Bool) (f x y : Nat) :=
  every (every (implies (.mem 1 (y+2)) (atIndex mul (f+2) (x+2) 1)))

def restrictAdvance (mul : Bool) :
    Derives 6 [successor 4 3,advances mul 1 5 3,(advances mul 1 5 4).neg] := by
  refine counterexample (A := every (implies (.mem 1 6) (atIndex mul 3 7 1)))
    (.tail _ (.tail _ (.head _))) ?_
  refine counterexample (.head _) ?_
  refine denyImp (.head _) ?_
  refine .cut (.mem 1 5) (by decide) ?_ ?_
  · refine allAt (A := every (implies (.mem 1 7) (atIndex mul 5 9 1)))
      (u := 1) (by decide) (by cases mul <;> decide) ?_
    refine allAt (A := implies (.mem 2 6) (atIndex mul 4 8 2)) (u := 0) (by decide)
      (by cases mul <;> exact .head _) ?_
    refine mp (A := .mem 1 5) (B := atIndex mul 3 7 1)
      (by cases mul <;> exact .head _) (.tail _ (.tail _ (.head _))) ?_
    exact .clash (atIndex mul 3 7 1) (.head _) (by cases mul <;> decide)
  · refine .cut (index 1 6) (by decide) ?_ ?_
    · exact insideSucc (i := 1) (u := 6) (v := 5) (by decide)
        (by cases mul <;> decide) (.head _) (.tail _ (.head _))
    · exact indexFrom (i := 1) (j := 6) (.tail _ (.tail _ (.head _))) (.head _)

end Trace
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
