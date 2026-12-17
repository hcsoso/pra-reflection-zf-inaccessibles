import TimeTravelZF.CounterCompositeGraph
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

def sound (mul : Bool) (A B : Pattern) :
    Derives m [(failure A (Atom.tag 0)).neg,(failure B (Atom.tag 1)).neg,
      (bad mul false 0 1 2).neg,failure (operands mul A B) result] := by
  refine .witness _ (.tail _ (.tail _ (.tail _ (.head _)))) (.unpack (operands mul A B) result.neg (.head _) ?_)
  refine .cut (numeric mul) (numericWidth mul) ?_ ?_
  · apply weaken (read mul)
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨(.head _),(.tail _ (.tail _ (.head _))),by cases mul <;> exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))⟩
  · apply weaken (Atom.mono (raised A) (raised B) (Atom.tag 0) (Atom.tag 1) (graph mul))
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨(.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),(.tail _ (.head _)),(.head _)⟩

def complete (mul : Bool) (A B : Pattern) :
    Derives m [(failure (Atom.tag 0) A).neg,(failure (Atom.tag 1) B).neg,
      (bad mul true 0 1 2).neg,existsAt 0,existsAt 1,failure result (operands mul A B)] := by
  refine .witness _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.unpack result (operands mul A B).neg (.head _) ?_)
  refine .cut (numeric mul) (numericWidth mul) ?_ ?_
  · apply weaken (Atom.mono (Atom.tag 0) (Atom.tag 1) (raised A) (raised B) (graph mul))
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨(.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),(.head _),(.tail _ (.tail _ (.head _)))⟩
  · apply weaken (produce mul)
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨(.head _),(.tail _ (.head _)),by cases mul <;> exact (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),(.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))⟩

theorem atRaised (A : Pattern) (j : Nat) :
    atSlot (raised A) 2 j = atSlot A 3 j := by
  unfold atSlot raised
  rw [renameTwice]
  congr 1
  funext i
  cases i <;> rfl

def combine (mul : Bool) (a b : Signed.Term) := if mul then a.mul b else a.add b

theorem render (mul : Bool) (a b : Signed.Term) :
    operands mul (value a) (value b) = value (combine mul a b) := by
  unfold operands Atom.pair Atom.body graph
  rw [atRaised,atRaised,shiftedValue,shiftedValue,coincides]
  cases mul <;> rfl

end Composite
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
