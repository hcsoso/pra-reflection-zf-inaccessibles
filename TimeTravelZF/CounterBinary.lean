import TimeTravelZF.CounterLocalTrace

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

/-- Each induction step rules out one closed formula with three
witnesses. A downward failure gives a trace with a wrong output.
An upward failure gives the required output but denies the graph. -/
def triple (A B C D : Pattern) := (A.conj (B.conj (C.conj D.neg))).ex.ex.ex

def toward (mul up : Bool) (A B C : Pattern) :=
  if up then triple A B C (exactTrace mul 2 1 0)
  else triple A B (loose mul 2 1 0) C

def bad (mul up : Bool) (i j r : Nat) :=
  toward mul up (.value i 2) (.value j 1) (.value r 0)

def openThree {C D : Pattern} (h : triple A B C D ∈ Γ)
    (sub : Derives (m+3) (A :: B :: C :: D.neg :: ((Γ.map Pattern.lift).map Pattern.lift).map Pattern.lift)) :
    Derives m Γ := by
  refine .witness _ h (.witness _ (.head _) (.witness _ (.head _) ?_))
  refine .unpack A (B.conj (C.conj D.neg)) (.head _) ?_
  refine .unpack B (C.conj D.neg) (.tail _ (.head _)) ?_
  refine .unpack C D.neg (.tail _ (.head _)) ?_
  apply weaken sub
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | hx
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.head _))
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (hx)))))))))

def rejectThree {C D : Pattern} (h : triple A B C D ∈ Γ)
    (sub : Derives (m+3) [A,B,C,D.neg]) : Derives m Γ :=
  openThree h (weaken sub (by simp [List.cons_subset]))

def applyThree {C D : Pattern} (a : A ∈ Γ) (b : B ∈ Γ) (c : C ∈ Γ)
    (no : (A.conj (B.conj (C.conj D.neg))).neg ∈ Γ)
    (next : Derives m (D :: Γ)) : Derives m Γ := by
  refine .split A (B.conj (C.conj D.neg)) no ?_ ?_
  · exact .clash _ (.tail _ a) (.head _)
  · refine .split B (C.conj D.neg) (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ b)) (.head _)
    · refine .split C D.neg (.head _) ?_ ?_
      · exact .clash _ (.tail _ (.tail _ (.tail _ c))) (.head _)
      · refine .doubleNeg D (.head _) (weaken next (keep ?_ _))
        exact fun _ e => .tail _ (.tail _ (.tail _ e))

def applyDown (mul : Bool) (hx : X < m) (hy : Y < m) (hz : Z < m)
    (a : Pattern.value i X ∈ Γ) (b : Pattern.value j Y ∈ Γ) (c : loose mul X Y Z ∈ Γ)
    (no : (bad mul false i j r).neg ∈ Γ) (next : Derives m (.value r Z :: Γ)) : Derives m Γ := by
  refine .instanceAt ((Pattern.value i 2).conj ((Pattern.value j 1).conj
    ((loose mul 2 1 0).conj (Pattern.value r 0).neg))).ex.ex X hx no ?_
  refine .instanceAt ((Pattern.value i (X+2)).conj ((Pattern.value j 1).conj
    ((loose mul (X+2) 1 0).conj (Pattern.value r 0).neg))).ex Y hy (by cases mul <;> exact .head _) ?_
  refine .instanceAt ((Pattern.value i (X+1)).conj ((Pattern.value j (Y+1)).conj
    ((loose mul (X+1) (Y+1) 0).conj (Pattern.value r 0).neg))) Z hz (by cases mul <;> exact .head _) ?_
  refine applyThree (D := .value r Z) (.tail _ (.tail _ (.tail _ a))) (.tail _ (.tail _ (.tail _ b)))
    (.tail _ (.tail _ (.tail _ c))) (by cases mul <;> exact .head _) ?_
  exact weaken next (keep (fun _ e => .tail _ (.tail _ (.tail _ e))) _)

def applyUp (mul : Bool) (hx : X < m) (hy : Y < m) (hz : Z < m)
    (a : Pattern.value i X ∈ Γ) (b : Pattern.value j Y ∈ Γ) (c : Pattern.value r Z ∈ Γ)
    (no : (bad mul true i j r).neg ∈ Γ) (next : Derives m (exactTrace mul X Y Z :: Γ)) : Derives m Γ := by
  refine .instanceAt ((Pattern.value i 2).conj ((Pattern.value j 1).conj
    ((Pattern.value r 0).conj (exactTrace mul 2 1 0).neg))).ex.ex X hx no ?_
  refine .instanceAt ((Pattern.value i (X+2)).conj ((Pattern.value j 1).conj
    ((Pattern.value r 0).conj (exactTrace mul (X+2) 1 0).neg))).ex Y hy (by cases mul <;> exact .head _) ?_
  refine .instanceAt ((Pattern.value i (X+1)).conj ((Pattern.value j (Y+1)).conj
    ((Pattern.value r 0).conj (exactTrace mul (X+1) (Y+1) 0).neg))) Z hz (by cases mul <;> exact .head _) ?_
  refine applyThree (D := exactTrace mul X Y Z) (.tail _ (.tail _ (.tail _ a))) (.tail _ (.tail _ (.tail _ b)))
    (.tail _ (.tail _ (.tail _ c))) (by cases mul <;> exact .head _) ?_
  exact weaken next (keep (fun _ e => .tail _ (.tail _ (.tail _ e))) _)

end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
