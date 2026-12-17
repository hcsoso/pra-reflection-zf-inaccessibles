import TimeTravelZF.CounterCompositeRules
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

def eliminate (fit : A.width ≤ xs.length+1) (closed : Task xs ρ [A])
    (sub : Task xs ρ (A.neg :: Γ)) : Task xs ρ Γ :=
  Task.cutAt fit (closed.weaken (by simp [List.cons_subset])) sub

def computation (mul up : Bool) (x y : Term n) (xs : List (Term n)) :
    Task xs (Code.labels mul x y) [bad mul up 0 1 2] where
  program := (arithmetic mul up).script x y
  cost := (arithmetic mul up).total x y
  run b env s := by
    have h := s.get (.head _)
    rw [Code.raw] at h
    exact Binary.refute mul up b env.scope h

def withComputation (mul up : Bool) (x y : Term n)
    (r : Task xs (Code.labels mul x y) ((bad mul up 0 1 2).neg :: Γ)) :
    Task xs (Code.labels mul x y) Γ :=
  eliminate (Nat.le_trans (by cases mul <;> cases up <;> decide :
    (bad mul up 0 1 2).width ≤ 0) (Nat.zero_le _)) (computation mul up x y xs) r

def witness (ρ : Rename.Slots n) (xs : List (Term n)) (j : Nat) :
    Task xs ρ [(existsAt j).neg] where
  program := ProductWitness.program (ρ j)
  cost := ProductWitness.cost (ρ j)
  run b env s := ProductWitness.run _ b env.scope (s.get (.head _))

def withWitness (j : Nat) (sub : Task xs ρ (existsAt j :: Γ)) : Task xs ρ Γ :=
  Task.cutAt (A := existsAt j) (by simp [existsAt,Atom.tag,Pattern.width])
    sub ((witness ρ xs j).weaken (by simp [List.cons_subset]))

variable {a₁ a₂ : Signed.Term}

def forward (mul : Bool) (c : Meaning xs (value a₁) x) (d : Meaning xs (value a₂) y) :
    Task xs (Code.labels mul x y) [failure (value (combine mul a₁ a₂)) result] := by
  rw [← render]
  refine withComputation mul false x y ?_
  refine eliminate (Atom.fitsFail (B := Atom.tag 1) d.width (by simp only [Atom.tag,Pattern.width]; omega))
    (Atom.sound (ρ := Code.labels mul x y) (a₁ := a₂) 1 d) ?_
  refine eliminate (Atom.fitsFail (B := Atom.tag 0) c.width (by simp only [Atom.tag,Pattern.width]; omega))
    (Atom.sound (ρ := Code.labels mul x y) (a₁ := a₁) 0 c) ?_
  exact Task.fixed (sound mul _ _)

def backward (mul : Bool) (c : Meaning xs (value a₁) x) (d : Meaning xs (value a₂) y) :
    Task xs (Code.labels mul x y) [failure result (value (combine mul a₁ a₂))] := by
  rw [← render]
  refine withWitness 1 (withWitness 0 (withComputation mul true x y ?_))
  refine eliminate (Atom.fitsFail (A := Atom.tag 1) (by simp only [Atom.tag,Pattern.width]; omega) d.width)
    (Atom.complete (ρ := Code.labels mul x y) (a₁ := a₂) 1 d) ?_
  refine eliminate (Atom.fitsFail (A := Atom.tag 0) (by simp only [Atom.tag,Pattern.width]; omega) c.width)
    (Atom.complete (ρ := Code.labels mul x y) (a₁ := a₁) 0 c) ?_
  exact Task.fixed (complete mul _ _)

def meaning (mul : Bool) (ok : (combine mul a₁ a₂).arity ≤ xs.length)
    (c : Meaning xs (value a₁) x) (d : Meaning xs (value a₂) y) :
    Meaning xs (value (combine mul a₁ a₂)) (Code.eval mul x y) where
  width := fitsValue _ ok
  sound := replaceOne (forward mul c d)
    (by intro Δ; unfold result; rw [← Atom.tagged]; exact .refl _)
  complete := replaceOne (backward mul c d)
    (by intro Δ; unfold result; rw [← Atom.taggedBack]; exact .refl _)

end Composite
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
