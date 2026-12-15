import TimeTravelZF.HistoryCodes
import TimeTravelZF.PairPrograms

set_option autoImplicit false

/-! A positive number of parent steps on a nonempty history gives a proper prefix.
The number of moves is bounded by the history code, so a bounded search through
parent iterates suffices. This module verifies the evaluation of that program. -/

namespace TimeTravelZF.Arithmetic.Program

open Stopping
open Game (Move historyCode)

private def parent : Program 1 := leftCode.apply₁ pred

private theorem parent_nil : parent.eval (Fin.cases 0 Fin.elim0) = 0 := rfl

private theorem parent_snoc (h : List Move) (m : Move) :
    parent.eval (Fin.cases (historyCode (h ++ [m])) Fin.elim0) = historyCode h := by
  rw [Game.historyCode_snoc]
  exact (eval_fields_node (historyCode h) m.code).1

/-- The first input is the number of parent steps, and the second is the starting code. -/
private def iterate (f : Program 1) : Program 2 := .recNat (.proj 0) (f.apply₁ (.proj 1))

private theorem iterate_succ (f : Program 1) (i n : Nat) :
    (iterate f).eval (two (i + 1) n) =
      f.eval (Fin.cases ((iterate f).eval (two i n)) Fin.elim0) := rfl

private def ancestor : Program 2 := iterate parent

private theorem ancestor_zero (n : Nat) : ancestor.eval (two 0 n) = n := rfl

private theorem ancestor_succ (i n : Nat) :
    ancestor.eval (two (i + 1) n) =
      parent.eval (Fin.cases (ancestor.eval (two i n)) Fin.elim0) :=
  iterate_succ parent i n

private theorem ancestor_parent (i n : Nat) :
    ancestor.eval (two (i + 1) n) =
      ancestor.eval (two i (parent.eval (Fin.cases n Fin.elim0))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ancestor_succ (i + 1) n, ancestor_succ i (parent.eval (Fin.cases n Fin.elim0)), ih]

private theorem ancestor_nil (i : Nat) : ancestor.eval (two i 0) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ancestor_succ, ih, parent_nil]

private theorem ancestor_reverse (h : List Move) (i : Nat) :
    ancestor.eval (two i (historyCode h.reverse)) =
      historyCode (h.reverse.take (h.length - i)) := by
  induction h generalizing i with
  | nil => simp [ancestor_nil]
  | cons m h ih =>
    cases i with
    | zero =>
      have len : (h.reverse ++ [m]).length = h.length + 1 := by simp
      rw [ancestor_zero, List.reverse_cons, List.length_cons, Nat.sub_zero, ← len, List.take_length]
    | succ i =>
      rw [List.reverse_cons, ancestor_parent, parent_snoc, ih]
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [List.take_append_of_le_length (by simp)]

private theorem ancestor_history (h : List Move) (i : Nat) :
    ancestor.eval (two i (historyCode h)) = historyCode (h.take (h.length - i)) := by
  simpa only [List.reverse_reverse, List.length_reverse] using ancestor_reverse h.reverse i

private theorem length_le_code_reverse (h : List Move) :
    h.reverse.length ≤ historyCode h.reverse := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons m h ih =>
    simp only [List.reverse_cons, List.length_append, List.length_singleton, Game.historyCode_snoc]
    exact Nat.le_trans (Nat.succ_le_succ ih) (Coding.left_lt_node _ _)

private theorem length_le_code (h : List Move) : h.length ≤ historyCode h := by
  simpa only [List.reverse_reverse] using length_le_code_reverse h.reverse

private theorem ancestor_found (h k : List Move) :
    (∃ i, 0 < i ∧ i ≤ historyCode k ∧
      ancestor.eval (two i (historyCode k)) = historyCode h) ↔ Proper h k := by
  constructor
  · rintro ⟨i, positive, bound, sameCode⟩
    rw [ancestor_history] at sameCode
    have same : k.take (k.length - i) = h := by
      simpa only [Game.decodeHistory_code, Option.some.injEq]
        using congrArg Game.decodeHistory sameCode
    have nonempty : 0 < k.length := by
      cases k with
      | nil => simp at bound; omega
      | cons m k => exact Nat.succ_pos _
    refine ⟨k.drop (k.length - i), List.length_pos_iff.mp ?_, ?_⟩
    · rw [List.length_drop]
      omega
    · rw [← same, List.take_append_drop]
  · rintro ⟨b, nonempty, rfl⟩
    refine ⟨b.length, List.length_pos_iff.mpr nonempty, ?_, ?_⟩
    · exact Nat.le_trans (by simp) (length_le_code _)
    · rw [ancestor_history, List.length_append, Nat.add_sub_cancel]
      simp

private def testEqual {n : Nat} (x y : Program n) : Program n :=
  ifLt x y (.zero n) (ifLt y x (.zero n) (succ.apply₁ (.zero n)))

private theorem eval_testEqual {n : Nat} (x y : Program n) (ρ : Fin n → Nat) :
    (testEqual x y).eval ρ = if x.eval ρ = y.eval ρ then 1 else 0 := by
  simp only [testEqual, eval_ifLt]
  change (if x.eval ρ < y.eval ρ then 0 else if y.eval ρ < x.eval ρ then 0 else 1) = _
  by_cases eq : x.eval ρ = y.eval ρ
  · simp [eq]
  · by_cases lt : x.eval ρ < y.eval ρ
    · simp [lt, eq]
    · have gt : y.eval ρ < x.eval ρ := by omega
      simp [lt, gt, eq]

/-- Search the positive step counts up to the first input. The other inputs are the
target and starting history codes. The accumulator stays at one after a match. -/
private def search : Program 3 :=
  let next : Program 4 := ancestor.apply₂ (succ.apply₁ (.proj 0)) (.proj 3)
  .recNat (.zero 2) (ifZero.apply₃ (.proj 1) (testEqual next (.proj 2)) (succ.apply₁ (.zero 4)))

private theorem search_succ (i a b : Nat) :
    search.eval (three (i + 1) a b) =
      if search.eval (three i a b) = 0 then
        (if ancestor.eval (two (i + 1) b) = a then 1 else 0)
      else 1 := by
  let ρ : Fin 4 → Nat := Fin.cases i (three (search.eval (three i a b)) a b)
  change ifZero.eval (three (search.eval (three i a b))
    ((testEqual (ancestor.apply₂ (succ.apply₁ (.proj 0)) (.proj 3)) (.proj 2)).eval ρ)
    1) = _
  rw [eval_ifZero, eval_testEqual]
  rfl

private theorem exists_step_succ (P : Nat → Prop) (i : Nat) :
    (∃ j, 0 < j ∧ j ≤ i + 1 ∧ P j) ↔ (∃ j, 0 < j ∧ j ≤ i ∧ P j) ∨ P (i + 1) := by
  constructor
  · rintro ⟨j, positive, bounded, ok⟩
    by_cases h : j ≤ i
    · exact .inl ⟨j, positive, h, ok⟩
    · have last : j = i + 1 := by omega
      exact .inr (last ▸ ok)
  · rintro (⟨j, positive, bounded, ok⟩ | last)
    · exact ⟨j, positive, Nat.le.step bounded, ok⟩
    · exact ⟨i + 1, Nat.succ_pos i, Nat.le_refl _, last⟩

private theorem search_spec (i a b : Nat) :
    (search.eval (three i a b) = 0 ∨ search.eval (three i a b) = 1) ∧
    (search.eval (three i a b) = 1 ↔
      ∃ j, 0 < j ∧ j ≤ i ∧ ancestor.eval (two j b) = a) := by
  induction i with
  | zero =>
    change (0 = 0 ∨ 0 = 1) ∧
      (0 = 1 ↔ ∃ j, 0 < j ∧ j ≤ 0 ∧ ancestor.eval (two j b) = a)
    refine ⟨.inl rfl, ⟨fun h ↦ (Nat.zero_ne_one h).elim, ?_⟩⟩
    rintro ⟨j, positive, bound, _⟩
    omega
  | succ i ih =>
    rw [search_succ, exists_step_succ]
    rcases ih.1 with zero | one
    · have earlier : ¬ ∃ j, 0 < j ∧ j ≤ i ∧ ancestor.eval (two j b) = a := by
        intro e
        exact Nat.zero_ne_one (zero.symm.trans (ih.2.mpr e))
      by_cases hit : ancestor.eval (two (i + 1) b) = a <;> simp [zero, earlier, hit]
    · have earlier := ih.2.mp one
      simp [one, earlier]

/-- Test whether the first history code denotes a proper prefix of the second.
The equation below applies to codes of histories. -/
def properHistory : Program 2 :=
  search.apply₃ (.proj 1) (.proj 0) (.proj 1)

theorem eval_properHistory (h k : List Move) :
    properHistory.eval (two (historyCode h) (historyCode k)) = 1 ↔ Proper h k := by
  change search.eval (three (historyCode k) (historyCode h) (historyCode k)) = 1 ↔ Proper h k
  exact (search_spec _ _ _).2.trans (ancestor_found h k)

end TimeTravelZF.Arithmetic.Program
