import TimeTravelZF.CounterProductRun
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
namespace Binary
open Graph.Trace
variable {mul : Bool} {m : Nat} {B U V : Pattern}
namespace Composite
def raised (A : Pattern) := A.rename (ZF.up Nat.succ)
def graph (mul : Bool) := exactTrace mul 1 0 2
def operands (mul : Bool) (A B : Pattern) := Atom.pair (raised A) (raised B) (graph mul)
def numeric (mul : Bool) := Atom.pair (Atom.tag 0) (Atom.tag 1) (graph mul)
def result := Atom.tag 2

theorem numericWidth (mul : Bool) : (numeric mul).width ≤ m+1 := by
  have e : (numeric mul).width ≤ 1 := by cases mul <;> decide
  omega

def readAt (mul : Bool) :
    Derives (m+3) [.value 0 1,.value 1 0,graph mul,(bad mul false 0 1 2).neg,
      (Pattern.value 2 2).neg] := by
  refine .cut (loose mul 1 0 2) (Nat.le_trans (by cases mul <;> decide :
    (loose mul 1 0 2).width ≤ 3) (by omega)) ?_ ?_
  · refine applyDown (i := 0) (j := 1) (r := 2) mul (X := 1) (Y := 0) (Z := 2)
      (by omega) (by omega) (by omega) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) ?_
    exact .clash (.value 2 2) (.head _) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact Trace.forget (A := coverage 0 1) (B := functional 0 1) (C := Trace.tail mul 1 0 2)
      (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)

def read (mul : Bool) :
    Derives (m+1) [numeric mul,result.neg,(bad mul false 0 1 2).neg] := by
  refine .witness (Atom.body (Atom.tag 0) (Atom.tag 1) (graph mul)).ex (.head _)
    (.witness _ (.head _) ?_)
  refine .unpack (.value 0 1) ((Pattern.value 1 0).conj (graph mul)) (.head _) ?_
  refine .unpack (.value 1 0) (graph mul) (.tail _ (.head _)) ?_
  apply weaken (readAt mul)
  simp only [List.cons_subset,List.nil_subset, and_true]
  exact ⟨(.tail _ (.tail _ (.head _))),(.head _),(.tail _ (.head _)),by cases mul <;> exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))⟩

def produceAt (mul : Bool) :
    Derives (m+3) [.value 0 1,.value 1 0,.value 2 2,(bad mul true 0 1 2).neg,
      (Atom.twice (numeric mul)).neg] := by
  refine applyUp (i := 0) (j := 1) (r := 2) mul (X := 1) (Y := 0) (Z := 2)
    (by omega) (by omega) (by omega) (.head _) (.tail _ (.head _)) (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _)))) ?_
  refine Atom.instantiate (Atom.body (Atom.tag 0) (Atom.tag 1) (graph mul)) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_
  refine .split (.value 0 1) ((Pattern.value 1 0).conj (graph mul)) (.head _) ?_ ?_
  · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)
  · refine .split (.value 1 0) (graph mul) (.head _) ?_ ?_
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.head _)
    · exact .clash _ (.tail _ (.tail _ (.tail _ (.head _)))) (.head _)

def existsAt (j : Nat) := (Atom.tag j).ex

def produce (mul : Bool) :
    Derives (m+1) [(numeric mul).neg,result,(bad mul true 0 1 2).neg,existsAt 0,existsAt 1] := by
  refine .witness (.value 0 0) (.tail _ (.tail _ (.tail _ (.head _)))) (.witness (.value 1 0) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) ?_)
  apply weaken (produceAt mul)
  simp only [List.cons_subset,List.nil_subset, and_true]
  exact ⟨(.tail _ (.head _)),(.head _),(.tail _ (.tail _ (.tail _ (.head _)))),by cases mul <;> exact (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),(.tail _ (.tail _ (.head _)))⟩

end Composite
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
