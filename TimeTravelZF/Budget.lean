import Std

set_option autoImplicit false

/-! Numerical invariants for translating paper draws and trips to upstream Dots moves.
The history simulation also needs the separate relations on slots, edges, and saved pages. -/

namespace TimeTravelZF.Budget

/-- Upstream starting control and birth credit for a paper budget `N`. -/
def upstreamBudget (N : Nat) : Nat := 3 * N + 2

/-- A paper page with drawing counter `d` corresponds to an upstream page at control `q`.
The reserved `N` units let a trip use the paper key's credit even when either page has
little drawing budget left. -/
structure Counter (N d q : Nat) : Prop where
  positive : 0 < d
  le_budget : d ≤ N
  reserve : N + 2 * d ≤ q

/-- Both initial roofs can be made by one black write. Its control also applies to both
archived pages for those births. -/
theorem seed (N : Nat) (hN : 0 < N) :
    0 < upstreamBudget N ∧ Counter N N (upstreamBudget N - 1) := by
  unfold upstreamBudget
  exact ⟨by omega, hN, Nat.le_refl N, by omega⟩

/-- A draw is two upstream writes. The first saved control is used for all inserts,
and the second for all roofs and the resulting page. -/
structure Draw (N newDrawingCounter beforeWrites : Nat) : Prop where
  canWriteInserts : 0 < beforeWrites
  canWriteRoofs : 0 < beforeWrites - 1
  inserts : Counter N newDrawingCounter (beforeWrites - 1)
  roofs : Counter N newDrawingCounter (beforeWrites - 1 - 1)

theorem draw_nonreset {N d q : Nat} (h : Counter N d q) (ordinary : 1 < d) :
    Draw N (d - 1) q := by
  obtain ⟨_, hd, reserve⟩ := h
  exact ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩⟩

/-- At `d = 1`, a legal descend at the paper base sets the upstream control to
`upstreamBudget N`. Both systems then use the base as their pointer. -/
theorem draw_reset {N q : Nat} (h : Counter N 1 q) : Draw N N (upstreamBudget N) := by
  have hN := h.le_budget
  unfold upstreamBudget
  exact ⟨by omega, by omega, ⟨by omega, Nat.le_refl N, by omega⟩,
    ⟨by omega, Nat.le_refl N, by omega⟩⟩

/-- Upstream fold checks the current control, the key's credit, and the saved control. -/
def tripCredit (currentQ keyBound savedQ : Nat) : Nat := min currentQ (min keyBound savedQ)

theorem trip_credit_ge {N d e currentQ keyBound savedQ credit : Nat}
    (current : Counter N d currentQ) (saved : Counter N e savedQ)
    (credit_le_budget : credit ≤ N) (credit_le_bound : credit ≤ keyBound) :
    credit ≤ tripCredit currentQ keyBound savedQ := by
  have hc := current.reserve
  have hs := saved.reserve
  unfold tripCredit
  omega

theorem trip_allowed {N d e currentQ keyBound savedQ credit : Nat}
    (current : Counter N d currentQ) (saved : Counter N e savedQ)
    (positive : 0 < credit) (credit_le_budget : credit ≤ N) (credit_le_bound : credit ≤ keyBound) :
    0 < tripCredit currentQ keyBound savedQ :=
  Nat.lt_of_lt_of_le positive (trip_credit_ge current saved credit_le_budget credit_le_bound)

/-- A full paper credit can occur only at an upstream occurrence of offset zero.
The other implications track the credit upper bound in the paper and its lower bound
in the upstream game. -/
structure Dot (N credit bound offset : Nat) : Prop where
  credit_le_budget : credit ≤ N
  credit_le_bound : credit ≤ bound
  full_zero : credit = N → offset = 0

theorem Dot.birth (N : Nat) : Dot N N (upstreamBudget N) 0 := by
  unfold upstreamBudget
  exact ⟨Nat.le_refl N, by omega, fun _ ↦ rfl⟩

/-- The future copy takes both minima. Its paper credit is strictly below `N`,
so its upstream offset may be shifted by any restored width. -/
theorem Dot.future {N credit bound offset keyCredit cap : Nat}
    (dot : Dot N credit bound offset) (positive : 0 < keyCredit) (budget : keyCredit ≤ N)
    (clipping : keyCredit ≤ cap) (restoredWidth : Nat) :
    Dot N (min credit (keyCredit - 1)) (min bound (cap - 1)) (restoredWidth + offset) := by
  have credit_le_budget := dot.credit_le_budget
  have credit_le_bound := dot.credit_le_bound
  refine ⟨by omega, by omega, ?_⟩
  intro full
  omega

/-- Restore the saved counter unchanged, and clip each future dot using the
upstream fold credit. The past copy keeps its own `Dot` invariant verbatim. -/
theorem trip {N d e currentQ savedQ keyCredit keyBound keyOffset credit bound offset : Nat}
    (current : Counter N d currentQ) (saved : Counter N e savedQ)
    (key : Dot N keyCredit keyBound keyOffset) (positive : 0 < keyCredit)
    (future : Dot N credit bound offset) (restoredWidth : Nat) :
    let cap := tripCredit currentQ keyBound savedQ
    0 < cap ∧ Counter N e savedQ ∧
      Dot N (min credit (keyCredit - 1)) (min bound (cap - 1)) (restoredWidth + offset) := by
  dsimp only
  have enough := trip_credit_ge current saved key.credit_le_budget key.credit_le_bound
  exact ⟨Nat.lt_of_lt_of_le positive enough, saved,
    future.future positive key.credit_le_budget enough restoredWidth⟩

end TimeTravelZF.Budget
