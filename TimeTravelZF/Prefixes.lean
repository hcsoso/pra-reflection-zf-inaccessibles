import TimeTravelZF.Projection

/-!
# Extracting one move per stage

Section 8 uses a single schedule for each proof code. Stage `j` may add many moves and
replace the annotation entirely. Its first `j` moves agree with the first `j` scheduled
moves because extensions never change an earlier move.

This is a Lean proof about total functions. A PRA application still needs primitive
recursive codes for the machine and the game, a proof of local progress for the actual
checker, and a formalization of the finite induction below in PRA.
-/

set_option autoImplicit false

namespace TimeTravelZF.Prefixes

variable {Move Annotation : Type}

/-- The proposed moves with indices strictly below `j`, in order. -/
def first (f : Nat → Move) (j : Nat) : List Move :=
  (List.range j).map f

/-- Stopping for just one proposed schedule at the chosen budget. -/
def StopAt (Legal : List Move → Prop) (f : Nat → Move) : Prop :=
  ∃ j, ¬ Legal (first f j)

/-- Proof codes are natural numbers. The step has a value even on malformed data. -/
structure Machine (Move Annotation : Type) where
  passes : Nat → Bool
  initial : Nat → Annotation
  check : Nat → List Move → Annotation → Bool
  step : Nat → List Move × Annotation → List Move × Annotation
  fallback : Move

namespace Machine

variable (M : Machine Move Annotation)

/-- The history and active annotation after `j` blocks for code `p`. -/
def stage (p : Nat) : Nat → List Move × Annotation
  | 0 => ([], M.initial p)
  | j + 1 => M.step p (stage p j)

/-- Select move `i` from the result of exactly `i + 1` iterations. -/
def schedule (p i : Nat) : Move :=
  ((M.stage p (i + 1)).1[i]?).getD M.fallback

/-- Local guarantees for a proof that passes. No condition compares the annotations
at successive stages. Only the move list has to extend. -/
structure Progress (p : Nat) (Legal : List Move → Prop) : Prop where
  start : Legal [] ∧ M.check p [] (M.initial p) = true
  advance : ∀ h z, Legal h → M.check p h z = true →
    Legal (M.step p (h, z)).1 ∧
    M.check p (M.step p (h, z)).1 (M.step p (h, z)).2 = true ∧
    Proper h (M.step p (h, z)).1

variable {M} {p : Nat} {Legal : List Move → Prop}

/-- The finite induction includes the exact prefix equality. In particular the fallback
is never needed under these local guarantees. -/
theorem stages (progress : M.Progress p Legal) (j : Nat) :
    Legal (M.stage p j).1 ∧
    M.check p (M.stage p j).1 (M.stage p j).2 = true ∧
    j ≤ (M.stage p j).1.length ∧
    first (M.schedule p) j = (M.stage p j).1.take j := by
  induction j with
  | zero => exact ⟨progress.start.1, progress.start.2, Nat.zero_le _, rfl⟩
  | succ j ih =>
    obtain ⟨law, ok, len, agree⟩ := ih
    have next : Legal (M.stage p (j + 1)).1 ∧
        M.check p (M.stage p (j + 1)).1 (M.stage p (j + 1)).2 = true ∧
        Proper (M.stage p j).1 (M.stage p (j + 1)).1 :=
      progress.advance _ _ law ok
    obtain ⟨law', ok', b, nonempty, ext⟩ := next
    have bound : j < (M.stage p (j + 1)).1.length := by
      rw [ext, List.length_append]
      exact Nat.lt_of_le_of_lt len (Nat.lt_add_of_pos_right (List.length_pos_iff.mpr nonempty))
    refine ⟨law', ok', bound, ?_⟩
    have old : (M.stage p (j + 1)).1.take j = (M.stage p j).1.take j := by
      rw [ext, List.take_append_of_le_length len]
    have selected : M.schedule p j = (M.stage p (j + 1)).1[j] := by
      rw [schedule, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩]
      rfl
    rw [List.take_succ_eq_append_getElem bound, old, ← agree, ← selected]
    simp [first, List.range_succ]

/-- Prefix closure transfers legality from whole blocks to every scheduled prefix. -/
theorem legal_prefix (closed : ∀ h b, Legal (h ++ b) → Legal h)
    (ready : M.passes p = true → M.Progress p Legal) (passed : M.passes p = true) (j : Nat) :
    Legal (first (M.schedule p) j) := by
  obtain ⟨law, _, _, agree⟩ := stages (ready passed) j
  rw [agree]
  apply closed _ ((M.stage p j).1.drop j)
  rw [List.take_append_drop]
  exact law

/-- A single stopping instance for this schedule excludes this proof code. -/
theorem reject (closed : ∀ h b, Legal (h ++ b) → Legal h)
    (ready : M.passes p = true → M.Progress p Legal)
    (stop : StopAt Legal (M.schedule p)) : M.passes p = false := by
  obtain ⟨j, illegal⟩ := stop
  cases passed : M.passes p with
  | false => rfl
  | true => exact (illegal (legal_prefix closed ready passed j)).elim

/-- Uniform specialization to the budget computed from each proof code. The stopping
hypothesis concerns only the function `fun _ p i ↦ M.schedule p i` of budget, code and index. -/
theorem reject_all (M : Machine Move Annotation) (legal : Nat → List Move → Prop)
    (budget : Nat → Nat) (positive : ∀ p, M.passes p = true → 1 ≤ budget p)
    (closed : ∀ N h b, legal N (h ++ b) → legal N h)
    (ready : ∀ p, M.passes p = true → M.Progress p (legal (budget p)))
    (stop : ∀ N p, 1 ≤ N → StopAt (legal N) (M.schedule p)) :
    ∀ p, M.passes p = false := by
  intro p
  cases passed : M.passes p with
  | false => rfl
  | true =>
    have stopped := stop (budget p) p (positive p passed)
    exact Bool.noConfusion (passed.symm.trans (reject (closed _) (ready p) stopped))

end Machine
end TimeTravelZF.Prefixes
