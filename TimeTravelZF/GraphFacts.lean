import Dots.Graph

set_option autoImplicit false

/-! The finite saturation algorithm retains its input identifications and arrows.
The elimination rules apply to the actual upstream `Dots.Graph.saturate`. -/

namespace TimeTravelZF.GraphFacts

open Dots Dots.Graph

variable {n i j k l : Nat} {e glue arrows : Edges}

theorem mem_select {p : Nat → Nat → Bool} :
    (i, j) ∈ select n p ↔ i < n ∧ j < n ∧ p i j = true := by
  simp [select]

private theorem select_bounds {p : Nat → Nat → Bool} (h : (i, j) ∈ select n p) :
    i < n ∧ j < n := ⟨(mem_select.mp h).1, (mem_select.mp h).2.1⟩

private def advance (n : Nat) (r : Edges) (m : Nat) : Edges :=
  select n fun x y ↦ r.contains (x, y) || (r.contains (x, m) && r.contains (m, y))

private structure Stage (n : Nat) (e : Edges) (m : Nat) (r : Edges) : Prop where
  bounds : ∀ {x y : Nat}, (x, y) ∈ r → x < n ∧ y < n
  includes : ∀ {x y : Nat}, (x, y) ∈ e → (x, y) ∈ r
  minimal : ∀ (R : Nat → Nat → Prop),
    (∀ {x y z : Nat}, R x y → R y z → R x z) →
    (∀ {x y : Nat}, (x, y) ∈ e → R x y) → ∀ {x y : Nat}, (x, y) ∈ r → R x y
  compose : ∀ {x y z : Nat}, y < m → (x, y) ∈ r → (y, z) ∈ r → (x, z) ∈ r

private theorem Stage.next {m : Nat} {r : Edges} (stage : Stage n e m r) :
    Stage n e (m + 1) (advance n r m) := by
  have step {x y : Nat} : (x, y) ∈ advance n r m ↔
      (x, y) ∈ r ∨ (x, m) ∈ r ∧ (m, y) ∈ r := by
    simp only [advance, mem_select, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
    · exact h.elim (fun a ↦ (stage.bounds a).1) (fun a ↦ (stage.bounds a.1).1)
    · exact h.elim (fun a ↦ (stage.bounds a).2) (fun a ↦ (stage.bounds a.2).2)
  refine ⟨select_bounds, fun h ↦ step.mpr (.inl (stage.includes h)), ?_, ?_⟩
  · intro R trans seed x y h
    rcases step.mp h with h | ⟨first, last⟩
    · exact stage.minimal R trans seed h
    · exact trans (stage.minimal R trans seed first) (stage.minimal R trans seed last)
  · intro x y z hy first last
    apply step.mpr
    rw [step] at first last
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with lt | rfl
    · rcases first with first | ⟨first, bridge₁⟩ <;> rcases last with last | ⟨bridge₂, last⟩
      · exact .inl (stage.compose lt first last)
      · exact .inr ⟨stage.compose lt first bridge₂, last⟩
      · exact .inr ⟨first, stage.compose lt bridge₁ last⟩
      · exact .inr ⟨first, last⟩
    · exact .inr ⟨first.elim id And.left, last.elim id And.right⟩

private theorem stage (bounded : ∀ {x y : Nat}, (x, y) ∈ e → x < n ∧ y < n) (m : Nat) :
    Stage n e m ((List.range m).foldl (advance n) e) := by
  induction m with
  | zero => exact ⟨bounded, id, fun _ _ seed ↦ seed, fun h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    exact ih.next

private def eqInput (n : Nat) (glue : Edges) : Edges :=
  select n fun x y ↦ x == y || glue.contains (x, y) || glue.contains (y, x)

private def stepInput (n : Nat) (eq arrows : Edges) : Edges :=
  select n fun a b ↦ arrows.any fun (x, y) ↦ eq.contains (a, x) && eq.contains (y, b)

private theorem mem_eqInput : (i, j) ∈ eqInput n glue ↔
    i < n ∧ j < n ∧ (i = j ∨ (i, j) ∈ glue ∨ (j, i) ∈ glue) := by
  simp only [eqInput, mem_select, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, or_assoc]

private theorem mem_stepInput {eq : Edges} : (i, j) ∈ stepInput n eq arrows ↔
    i < n ∧ j < n ∧ ∃ x y, (x, y) ∈ arrows ∧ (i, x) ∈ eq ∧ (y, j) ∈ eq := by
  simp only [stepInput, mem_select, List.any_eq_true, Prod.exists, Bool.and_eq_true,
    List.contains_iff_mem]

private theorem eq_stage : Stage n (eqInput n glue) n (saturate n glue arrows).same :=
  stage select_bounds n

private theorem down_stage :
    Stage n (stepInput n (saturate n glue arrows).same arrows) n (saturate n glue arrows).down :=
  stage select_bounds n

theorem same_bounds (h : (i, j) ∈ (saturate n glue arrows).same) : i < n ∧ j < n :=
  eq_stage.bounds h

theorem down_bounds (h : (i, j) ∈ (saturate n glue arrows).down) : i < n ∧ j < n :=
  down_stage.bounds h

theorem same_refl (hi : i < n) : (i, i) ∈ (saturate n glue arrows).same :=
  eq_stage.includes (mem_eqInput.mpr ⟨hi, hi, .inl rfl⟩)

theorem same_of_glue (hi : i < n) (hj : j < n) (h : (i, j) ∈ glue) :
    (i, j) ∈ (saturate n glue arrows).same :=
  eq_stage.includes (mem_eqInput.mpr ⟨hi, hj, .inr (.inl h)⟩)

theorem same_trans (first : (i, j) ∈ (saturate n glue arrows).same)
    (last : (j, k) ∈ (saturate n glue arrows).same) : (i, k) ∈ (saturate n glue arrows).same :=
  eq_stage.compose (same_bounds first).2 first last

theorem same_symm (h : (i, j) ∈ (saturate n glue arrows).same) :
    (j, i) ∈ (saturate n glue arrows).same := by
  apply eq_stage.minimal (fun a b ↦ (b, a) ∈ (saturate n glue arrows).same) _ _ h
  · exact fun a b ↦ same_trans b a
  · intro x y input
    obtain ⟨hx, hy, rfl | direct | reverse⟩ := mem_eqInput.mp input
    · exact same_refl hx
    · exact eq_stage.includes (mem_eqInput.mpr ⟨hy, hx, .inr (.inr direct)⟩)
    · exact same_of_glue hy hx reverse

/-- Any equivalence relation containing all input identifications contains the saturated
identifications. Only input identifications with endpoints below `n` are needed. -/
theorem same_elim {R : Nat → Nat → Prop} (equiv : Equivalence R)
    (g : ∀ {x y : Nat}, x < n → y < n → (x, y) ∈ glue → R x y)
    (h : (i, j) ∈ (saturate n glue arrows).same) : R i j := by
  apply eq_stage.minimal R equiv.trans _ h
  intro x y input
  obtain ⟨hx, hy, rfl | direct | reverse⟩ := mem_eqInput.mp input
  · exact equiv.refl _
  · exact g hx hy direct
  · exact equiv.symm (g hy hx reverse)

theorem same_labels (f : Nat → Nat)
    (g : ∀ {x y : Nat}, (x, y) ∈ glue → f x = f y)
    (h : (i, j) ∈ (saturate n glue arrows).same) : f i = f j :=
  same_elim (R := fun x y ↦ f x = f y) ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
    (fun _ _ hxy ↦ g hxy) h

theorem down_of_aliased_arrow {x y : Nat} (arrow : (x, y) ∈ arrows)
    (left : (i, x) ∈ (saturate n glue arrows).same)
    (right : (y, j) ∈ (saturate n glue arrows).same) : (i, j) ∈ (saturate n glue arrows).down :=
  down_stage.includes (mem_stepInput.mpr ⟨(same_bounds left).1, (same_bounds right).2,
    x, y, arrow, left, right⟩)

theorem down_of_arrow (hi : i < n) (hj : j < n) (h : (i, j) ∈ arrows) :
    (i, j) ∈ (saturate n glue arrows).down :=
  down_of_aliased_arrow h (same_refl hi) (same_refl hj)

theorem down_trans (first : (i, j) ∈ (saturate n glue arrows).down)
    (last : (j, k) ∈ (saturate n glue arrows).down) : (i, k) ∈ (saturate n glue arrows).down :=
  down_stage.compose (down_bounds first).2 first last

/-- A transitive relation containing the input arrows with arbitrary changes of endpoint
names also contains every saturated strict path. -/
theorem down_elim {R : Nat → Nat → Prop} (trans : ∀ {a b c : Nat}, R a b → R b c → R a c)
    (g : ∀ {a b x y : Nat}, (x, y) ∈ arrows → (a, x) ∈ (saturate n glue arrows).same →
      (y, b) ∈ (saturate n glue arrows).same → R a b)
    (h : (i, j) ∈ (saturate n glue arrows).down) : R i j := by
  apply down_stage.minimal R trans _ h
  intro a b edge
  obtain ⟨_, _, x, y, arrow, left, right⟩ := mem_stepInput.mp edge
  exact g arrow left right

theorem same_down_same (left : (i, j) ∈ (saturate n glue arrows).same)
    (strict : (j, k) ∈ (saturate n glue arrows).down)
    (right : (k, l) ∈ (saturate n glue arrows).same) : (i, l) ∈ (saturate n glue arrows).down := by
  let s := (saturate n glue arrows).same
  let d := (saturate n glue arrows).down
  let R := fun a b ↦ a < n ∧ b < n ∧ ∀ {x y : Nat}, (x, a) ∈ s → (b, y) ∈ s → (x, y) ∈ d
  have trans {a b c : Nat} (ab : R a b) (bc : R b c) : R a c := by
    refine ⟨ab.1, bc.2.1, ?_⟩
    intro x y xa cy
    have bb : (b, b) ∈ s := same_refl ab.2.1
    exact down_trans (ab.2.2 xa bb) (bc.2.2 bb cy)
  have step {a b x y : Nat} (arrow : (x, y) ∈ arrows) (ax : (a, x) ∈ s) (yb : (y, b) ∈ s) :
      R a b := ⟨(same_bounds ax).1, (same_bounds yb).2,
        fun pa bq ↦ down_of_aliased_arrow arrow (same_trans pa ax) (same_trans yb bq)⟩
  exact (down_elim (R := R) trans step strict).2.2 left right

end TimeTravelZF.GraphFacts
