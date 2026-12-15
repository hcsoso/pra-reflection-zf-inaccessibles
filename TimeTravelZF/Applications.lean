import TimeTravelZF.Game
import TimeTravelZF.Prefixes
import TimeTravelZF.Signed

/-!
# The two applications of local progress

These Lean implications isolate what the concrete compiler has to deliver. The first
uses one deterministic schedule. The second needs only a true answer to each single
request, and permits other witnesses when the same history is annotated again.
-/

set_option autoImplicit false

namespace TimeTravelZF
open Game

variable {Annotation : Type}

/-- A deterministic compiler with the local guarantees of §7 gives the contradiction
reduction for the actual game. Primitive recursive coding is a further obligation. -/
theorem reject_contradiction (machine : Prefixes.Machine Move Annotation)
    (budget : Nat → Nat) (positive : ∀ p, machine.passes p = true → 1 ≤ budget p)
    (ready : ∀ p, machine.passes p = true → machine.Progress p (Legal (budget p)))
    (stop : ∀ N p, 1 ≤ N → Prefixes.StopAt (Legal N) (machine.schedule p)) :
    ∀ p, machine.passes p = false :=
  machine.reject_all Legal budget positive closed ready stop

namespace Reflection

/-- A proposed refutation starts from one negative root query.
The formula, budget and list of clauses determine the side conditions. -/
structure Branch (Annotation : Type) where
  check : List Move → Annotation → Bool
  queries : List Move → Annotation → List Signed.Query
  start : Annotation

def Branch.checker (B : Branch Annotation) (A : Signed.Formula) (N : Nat) :
    Projection.Checker Move Annotation Signed.Query :=
  ⟨Legal N, B.check, B.queries, Signed.clauses A []⟩

/-- The projection formula only mentions the arithmetic conclusion and the finite tests. -/
def Branch.family (B : Branch Annotation) (A : Signed.Formula) (N : Nat) :=
  (B.checker A N).Projected (Signed.canonical A)

/-- Local progress and one maximality instance force the fixed conclusion.
The formula can have arbitrary quantifier depth. -/
theorem of_progress (A : Signed.Formula) (ρ : List Nat) (N : Nat) (positive : 0 < N)
    (B : Branch Annotation) (checked : B.check [] B.start = true)
    (root : ∀ q ∈ B.queries [] B.start, q = Signed.neg [] ρ)
    (progress : (B.checker A N).Progress)
    (maximal : MaximalityAt (Legal N) (B.family A N)) : A.Holds ρ := by
  apply Classical.byContradiction
  intro failure
  apply Projection.Checker.refute progress (Signed.canonical_valid A) maximal
  refine ⟨[], initial positive, B.start, checked, ?_⟩
  intro q hq
  rw [root q hq]
  exact (Signed.initial_negative A ρ).mpr failure

end Reflection
end TimeTravelZF
