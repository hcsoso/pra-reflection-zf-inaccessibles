import TimeTravelZF.Game
import TimeTravelZF.GraphFacts
import TimeTravelZF.Projection

set_option autoImplicit false

/-! History maximality gives ordinary induction. The construction uses only draws at the
first seed roof and gives the Lean-level implication for a predicate on natural numbers.
Formalizing proof codes over PRA requires a separate syntactic argument. -/

namespace TimeTravelZF.Induction

open Game

/-- Draw one insert and one roof at the first seed roof at each stage. -/
def history : Nat → List Move
  | 0 => []
  | j + 1 => history j ++ [.draw 0 1]

theorem history_length (j : Nat) : (history j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [history, ih]

theorem history_grows (j : Nat) : Proper (history j) (history (j + 1)) :=
  ⟨[.draw 0 1], by simp, rfl⟩

private structure SeedPair (b : Board) : Prop where
  width : 1 < b.dots.length
  roof : b.isRoof 1 = true
  below : b.below 0 1 = true

private theorem seed_pair (N : Nat) : SeedPair (seed N).now := by
  refine ⟨Nat.lt_succ_self 1, rfl, ?_⟩
  apply List.contains_iff_mem.mpr
  simp only [seed, State.birth, List.length_append, List.length_nil, List.length_cons]
  apply GraphFacts.down_of_arrow (by decide) (by decide)
  exact List.mem_append_right _ (by decide)

private theorem SeedPair.ceiling {b : Board} (pair : SeedPair b) : b.ceilings 0 ≠ [] := by
  have member : 1 ∈ b.ceilings 0 := by
    simp [Board.ceilings, pair.width, pair.roof, pair.below]
  intro empty
  rw [empty] at member
  exact List.not_mem_nil member

private theorem SeedPair.birth {s : State} (pair : SeedPair s.now) (N : Nat) (base : Option Nat) :
    SeedPair (s.birth N base).now := by
  refine ⟨?_, ?_, ?_⟩
  · have hw := pair.width
    simp [State.birth]
    omega
  · simpa only [Board.isRoof, State.birth, List.getElem?_append_left pair.width] using pair.roof
  · have h : (0, 1) ∈ s.now.graph.down := List.contains_iff_mem.mp pair.below
    simp only [Board.below, State.birth, List.contains_iff_mem]
    apply GraphFacts.down_of_arrow
    · have hw := pair.width
      omega
    · have hw := pair.width
      omega
    · exact List.mem_append_left _ h

private def afterDraw (N : Nat) (s : State) : State :=
  let decreased := { s with now := { s.now with budget := s.now.budget - 1 } }
  (decreased.birth N (some 0)).birth N none

private theorem afterDraw_pair {N : Nat} {s : State} (pair : SeedPair s.now) :
    SeedPair (afterDraw N s).now := by
  let t := { s with now := { s.now with budget := s.now.budget - 1 } }
  have decreased : SeedPair t.now := ⟨pair.width, pair.roof, pair.below⟩
  exact (decreased.birth (s := t) N (some 0)).birth N none

private theorem draw_eq {N : Nat} {s : State} (pair : SeedPair s.now)
    (budget : 1 < s.now.budget) : draw N s 0 1 = some (afterDraw N s) := by
  have base : 0 < s.now.dots.length := Nat.lt_trans (by decide) pair.width
  have positive : 0 < s.now.budget := Nat.lt_trans (by decide) budget
  have noRefill : s.now.budget ≠ 1 := by omega
  simp [draw, base, pair.ceiling, positive, noRefill, inserts, roofs, afterDraw, guard]

private def stateAfter (N : Nat) : Nat → State
  | 0 => seed N
  | j + 1 => afterDraw N (stateAfter N j)

private theorem run_history (m j : Nat) (within : j ≤ m) :
    run (m + 1) (seed (m + 1)) (history j) = some (stateAfter (m + 1) j) ∧
      SeedPair (stateAfter (m + 1) j).now ∧
      (stateAfter (m + 1) j).now.budget = m + 1 - j ∧
      (stateAfter (m + 1) j).now.pointer = none := by
  induction j with
  | zero => exact ⟨rfl, seed_pair _, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hrun, pair, hbudget, hpointer⟩ := ih (by omega)
    have canDraw : 1 < (stateAfter (m + 1) j).now.budget := by omega
    refine ⟨?_, afterDraw_pair pair, ?_, hpointer⟩
    · rw [history, run_append, hrun]
      simp [run, step, draw_eq pair canDraw, stateAfter]
    · change (stateAfter (m + 1) j).now.budget - 1 = m + 1 - (j + 1)
      omega

theorem history_legal {m j : Nat} (within : j ≤ m) : Legal (m + 1) (history j) :=
  ⟨Nat.succ_pos m, stateAfter (m + 1) j, (run_history m j within).1⟩

/-- The projected family counts down through failures of `P` while its histories extend. -/
def failures (P : Nat → Prop) (m : Nat) (h : List Move) : Prop :=
  ∃ j, j ≤ m ∧ h = history j ∧ ¬ P (m - j)

/-- One maximality instance at `m + 1` suffices for the induction conclusion at `m`. -/
theorem induction_at (P : Nat → Prop) (m : Nat) (base : P 0)
    (stepP : ∀ j, P j → P (j + 1))
    (maximal : MaximalityAt (Legal (m + 1)) (failures P m)) : P m := by
  apply Classical.byContradiction
  intro failure
  have initialFailure : failures P m (history 0) := ⟨0, Nat.zero_le m, rfl, by simpa using failure⟩
  obtain ⟨_, _, ⟨j, hj, rfl, currentFailure⟩, last⟩ :=
    maximal ⟨history 0, history_legal (Nat.zero_le m), initialFailure⟩
  have more : j + 1 ≤ m := by
    apply Classical.byContradiction
    intro stop
    have eq : m - j = 0 := by omega
    rw [eq] at currentFailure
    exact currentFailure base
  have nextFailure : ¬ P (m - (j + 1)) := by
    intro next
    have eq : m - (j + 1) + 1 = m - j := by omega
    exact currentFailure (eq ▸ stepP _ next)
  exact last (history (j + 1)) (history_legal more) (history_grows j)
    ⟨j + 1, more, rfl, nextFailure⟩

theorem ordinary_induction (P : Nat → Prop) (base : P 0) (stepP : ∀ j, P j → P (j + 1))
    (maximal : ∀ m, MaximalityAt (Legal (m + 1)) (failures P m)) : ∀ m, P m :=
  fun m ↦ induction_at P m base stepP (maximal m)

end TimeTravelZF.Induction
