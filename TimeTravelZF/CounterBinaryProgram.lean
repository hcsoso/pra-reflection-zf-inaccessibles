import TimeTravelZF.CounterBinaryTrail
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
open Numerals (moveContext moveScript)
open Conflict (subSlots subPattern subScript subCost litSlots)
variable {mul up : Bool} {m : Nat} {i j h : Term n}

open Code
open Strict (recursor baseEq stepEq)

/-- The recursive branch is always the second branch of the same cut.
Only its sibling and the initial deduction depend on the operation. -/
structure Scheme (mul up : Bool) where
  seed : {n : Nat} → Term n → Term n
  cost : {n : Nat} → Term n → Term n
  grow : {n : Nat} → Term n → Term n → Term n → Term n
  longer : {n : Nat} → Term n → Term n → Term n → Term n
  subSeed : ∀ {m n} (σ : Fin m → Term n) (x : Term m), (seed x).subst σ = seed (x.subst σ)
  subStart : ∀ {m n} (σ : Fin m → Term n) (x : Term m), (cost x).subst σ = cost (x.subst σ)
  subGrow : ∀ {m n} (σ : Fin m → Term n) (x i q : Term m),
    (grow x i q).subst σ = grow (x.subst σ) (i.subst σ) (q.subst σ)
  subLonger : ∀ {m n} (σ : Fin m → Term n) (x i t : Term m),
    (longer x i t).subst σ = longer (x.subst σ) (i.subst σ) (t.subst σ)
  baseRun : ∀ {n} {Δ : List (Formula n)} {x d g : Term n} (b : Term n),
    Proof Δ (inScope d g) → Proof Δ (present g (Code.claim mul up x .zero)) →
    Proof Δ (segment (seed x) d g b (cost x))
  growRun : ∀ {n} {Δ : List (Formula n)} {x i d g q b t : Term n},
    Proof Δ (inScope d g) → Proof Δ (present g (Code.claim mul up x (.unary .succ i))) →
    Proof Δ (segment q d (deeper mul up x i g) b t) →
    Proof Δ (segment (grow x i q) d g b (longer x i t))

namespace Scheme
variable (R : Scheme mul up)
def script (x i : Term n) := recursor (R.seed (.var 0)) (R.grow (.var 2) (.var 0) (.var 1)) x i
def total (x i : Term n) := recursor (R.cost (.var 0)) (R.longer (.var 2) (.var 0) (.var 1)) x i

def firstScript (x : Term n) : Proof Δ (.eq (script R x .zero) (R.seed x)) := by
  have h := baseEq (Δ := Δ) (R.seed (.var 0)) (R.grow (.var 2) (.var 0) (.var 1)) x
  rw [R.subSeed] at h
  exact h

def firstTotal (x : Term n) : Proof Δ (.eq (total R x .zero) (R.cost x)) := by
  have h := baseEq (Δ := Δ) (R.cost (.var 0)) (R.longer (.var 2) (.var 0) (.var 1)) x
  rw [R.subStart] at h
  exact h

def nextProgram (x i : Term n) :
    Proof Δ (.eq (script R x (.unary .succ i)) (R.grow x i (script R x i))) := by
  have h := stepEq (Δ := Δ) (R.seed (.var 0)) (R.grow (.var 2) (.var 0) (.var 1)) x i
  rw [R.subGrow] at h
  exact h

def nextTotal (x i : Term n) :
    Proof Δ (.eq (total R x (.unary .succ i)) (R.longer x i (total R x i))) := by
  have h := stepEq (Δ := Δ) (R.cost (.var 0)) (R.longer (.var 2) (.var 0) (.var 1)) x i
  rw [R.subLonger] at h
  exact h


end Scheme
end Binary
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
