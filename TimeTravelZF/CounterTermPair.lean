import TimeTravelZF.CounterNumericPair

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

namespace Atom
variable {U V : Pattern}

variable {a₁ a₂ : Signed.Term}

def tag (j : Nat) := Pattern.value j 0

theorem tagged (a : Signed.Term) (j : Nat) (ρ : Rename.Slots n) :
    Pattern.code (resultAt (ρ j)) Term.numeral (failure (value a) output) =
      Pattern.code ρ Term.numeral (failure (value a) (tag j)) := by
  simp only [failure,value,Pattern.code,Pattern.quoted]
  rfl

theorem taggedBack (a : Signed.Term) (j : Nat) (ρ : Rename.Slots n) :
    Pattern.code (resultAt (ρ j)) Term.numeral (failure output (value a)) =
      Pattern.code ρ Term.numeral (failure (tag j) (value a)) := by
  simp only [failure,value,Pattern.code,Pattern.quoted]
  rfl

def sound (j : Nat) (c : Meaning xs (value a₁) (ρ j)) :
    Task xs ρ [failure (value a₁) (tag j)] :=
  replaceOne c.sound (by intro Δ; rw [tagged]; exact .refl _)

def complete (j : Nat) (c : Meaning xs (value a₁) (ρ j)) :
    Task xs ρ [failure (tag j) (value a₁)] :=
  replaceOne c.complete (by intro Δ; rw [taggedBack]; exact .refl _)

theorem fitsFail (ha : A.width ≤ m+2) (hb : B.width ≤ m+2) :
    (failure A B).width ≤ m+1 := by
  simp only [failure,Pattern.width]
  omega

theorem fitsNumeric (lt : Bool) : (numeric lt).width ≤ m+1 := by
  have z : (numeric lt).width ≤ 0 := by cases lt <;> decide
  omega

def matrix (lt : Bool) (a b : Signed.Term) := pair (value a) (value b) (Relation.rel lt 1 0)

def positive (lt : Bool) (c : Meaning xs (value a₁) x) (d : Meaning xs (value a₂) y) :
    Given xs (Strict.slots x y) [(matrix lt a₁ a₂).neg] (test lt x y) := by
  refine Given.useFact (fitsFail (by simp only [tag,Pattern.width]; omega) c.width)
    (complete (ρ := Strict.slots x y) (a₁ := a₁) 0 c) ?_
  refine Given.useFact (fitsFail (by simp only [tag,Pattern.width]; omega) d.width)
    (complete (ρ := Strict.slots x y) (a₁ := a₂) 1 d) ?_
  refine Given.cutAt (fitsNumeric lt) ?_ ((yes lt x y xs).weaken (by simp [List.cons_subset]))
  exact Given.pureTask (Task.fixed (weaken (mono left right (value a₁) (value a₂) (Relation.rel lt 1 0))
    (by simp [List.cons_subset,left,right,tag,matrix,numeric])))

def negative (lt : Bool) (c : Meaning xs (value a₁) x) (d : Meaning xs (value a₂) y) :
    Given xs (Strict.slots x y) [matrix lt a₁ a₂] (test lt x y).neg := by
  refine Given.useFact (fitsFail c.width (by simp only [tag,Pattern.width]; omega))
    (sound (ρ := Strict.slots x y) (a₁ := a₁) 0 c) ?_
  refine Given.useFact (fitsFail d.width (by simp only [tag,Pattern.width]; omega))
    (sound (ρ := Strict.slots x y) (a₁ := a₂) 1 d) ?_
  refine Given.cutAt (fitsNumeric lt) ((no lt x y xs).weaken (by simp [List.cons_subset])) ?_
  exact Given.pureTask (Task.fixed (weaken (mono (value a₁) (value a₂) left right (Relation.rel lt 1 0))
    (by simp [List.cons_subset,left,right,tag,matrix,numeric])))

end Atom
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
