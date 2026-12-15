import TimeTravelZF.DrawReturn

/-!
# Regularity on the executable board

Each individual is a roof or lies below a roof. The retained seed pair supplies a
base for padding regardless of the pointer. When the counter reaches one, the
membership path supplies a ceiling for the refill at the chosen individual.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game.Regularity

open GraphFacts

variable {s u v : State} {b c e : Board} {N x y i j k a : Nat} {moves : List Move}

/-- The information about earlier occurrences needed during padding. -/
structure Preserves (b c : Board) : Prop where
  width : b.dots.length ≤ c.dots.length
  lookup : ∀ {i : Nat} {d : Dot}, b.dots[i]? = some d → c.dots[i]? = some d
  below : ∀ {i j}, i < b.dots.length → j < b.dots.length →
    b.below i j = true → c.below i j = true
  same : ∀ {i j}, i < b.dots.length → j < b.dots.length →
    b.same i j = true → c.same i j = true

theorem Preserves.refl (b : Board) : Preserves b b :=
  ⟨Nat.le_refl _, fun h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

theorem Preserves.trans (h : Preserves b c) (g : Preserves c e) : Preserves b e :=
  ⟨Nat.le_trans h.width g.width, fun p ↦ g.lookup (h.lookup p),
    fun hi hj p ↦ g.below (Nat.lt_of_lt_of_le hi h.width) (Nat.lt_of_lt_of_le hj h.width)
      (h.below hi hj p),
    fun hi hj p ↦ g.same (Nat.lt_of_lt_of_le hi h.width) (Nat.lt_of_lt_of_le hj h.width)
      (h.same hi hj p)⟩

theorem preserves_birth (s : State) (N : Nat) (base : Option Nat) :
    Preserves s.now (s.birth N base).now := by
  constructor
  · simp [State.birth]
  · intro i d h
    simp only [State.birth, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]
  · intro i j hi hj arrow
    simp only [Board.below, State.birth, List.contains_iff_mem] at arrow ⊢
    exact down_of_arrow (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
      (List.mem_append_left _ arrow)
  · intro i j hi hj eq
    simp only [Board.same, State.birth, List.contains_iff_mem] at eq ⊢
    exact same_of_glue (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) eq

private theorem preserves_inserts (s : State) (N k x : Nat) :
    Preserves s.now (inserts N k x s).now := by
  induction k generalizing s x with
  | zero => exact Preserves.refl _
  | succ _ ih => exact (preserves_birth s N (some x)).trans (ih _ _)

private theorem preserves_roofs (s : State) (N k : Nat) :
    Preserves s.now (roofs N k s).now := by
  induction k generalizing s with
  | zero => exact Preserves.refl _
  | succ _ ih => exact (preserves_birth s N none).trans (ih _)

theorem preserves_draw (ok : draw N s x k = some u) : Preserves s.now u.now := by
  simp only [draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  let start := { s with now := { s.now with
    budget := if s.now.budget == 1 then N else s.now.budget - 1
    pointer := if s.now.budget == 1 then some x else s.now.pointer } }
  have h : Preserves s.now start.now :=
    ⟨Nat.le_refl _, fun h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  exact h.trans ((preserves_inserts start N k x).trans (preserves_roofs _ N k))

/-- One of the two roof alternatives needed in the Regularity argument. -/
def Covered (b : Board) : Prop :=
  ∀ i, i < b.dots.length → ∃ r, r < b.dots.length ∧ b.isRoof r = true ∧
    (i = r ∨ b.below i r = true)

private theorem covered_birth (s : State) (N : Nat) : Covered (s.birth N none).now := by
  intro i hi
  simp only [State.birth, List.length_append, List.length_cons, List.length_nil] at hi
  refine ⟨s.now.dots.length, by simp [State.birth], by simp [Board.isRoof, State.birth], ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
  · right
    simp only [Board.below, State.birth, List.contains_iff_mem]
    exact down_of_arrow hi (Nat.lt_succ_self _)
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr lt, rfl⟩))
  · exact .inl eq

private theorem covered_roofs (s : State) (N k : Nat) : Covered (roofs N (k + 1) s).now := by
  induction k generalizing s with
  | zero => exact covered_birth _ _
  | succ _ ih => exact ih _

private theorem covered_draw (ok : draw N s x k = some u) : Covered u.now := by
  cases k with
  | zero =>
    simp only [draw, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, checked, _⟩ := ok
    simp [guard] at checked
  | succ k =>
    simp only [draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    exact covered_roofs _ _ _

private theorem guard_true {P : Prop} [Decidable P] {a : Unit}
    (ok : (guard P : Option Unit) = some a) : P := by
  by_cases h : P
  · exact h
  · simp [guard, h] at ok

/-- Extract the actual two inclusions from an arbitrary successful trip. -/
theorem travel_of_trip {z t : Nat} (ok : trip N s x z y t j = some u) :
    ∃ d : Travel s N x z y t j, u = d.out := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [tripBoard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨key, hx, upper, hz, first, hy, mark, ht, _, pair, past, page, pivot, hp,
    image, hi, _, test, rfl⟩ := hb
  have pairs := guard_true pair
  simp only [Bool.and_eq_true] at pairs
  exact ⟨⟨key, upper, first, mark, past, pivot, image, hx, hz, hy, ht, pairs.1.1, pairs.1.2,
    pairs.2, page, hp, hi, (guard_true test).2.1⟩, rfl⟩

private theorem shift_valid {z t : Nat} (d : Travel s N x z y t j)
    (hi : i < s.now.dots.length) : d.shift i < d.out.now.dots.length := by
  simp only [Travel.shift, Travel.out, paste, List.length_append, List.length_map]
  exact Nat.add_lt_add_left hi _

private theorem covered_trip {z t : Nat} (d : Travel s N x z y t j)
    (sat : s.now.Saturated) (cover : Covered s.now) : Covered d.out.now := by
  intro i hi
  by_cases past : i < d.past.dots.length
  · refine ⟨d.shift z, shift_valid d (List.getElem?_eq_some_iff.mp d.upperAt).choose,
      ?_, .inr (d.bridge past)⟩
    simp only [Board.isRoof, d.future_lookup d.upperAt]
    exact ((companion_iff _ _ _).mp d.pair).1
  · simp only [Travel.out, paste, List.length_append, List.length_map] at hi
    let a := i - d.past.dots.length
    have ha : a < s.now.dots.length := by unfold a; omega
    have eq : i = d.shift a := by unfold Travel.shift a; omega
    obtain ⟨r, hr, roof, path⟩ := cover a ha
    refine ⟨d.shift r, shift_valid d hr, ?_, ?_⟩
    · simp only [Board.isRoof, d.future_lookup (List.getElem?_eq_getElem hr)]
      rw [Board.isRoof, List.getElem?_eq_getElem hr] at roof
      exact roof
    · rw [eq]
      exact path.imp (congrArg d.shift) (d.future_below sat)

/-- The seed slots move on trips. We track their actual images in the replay. -/
theorem covered_run (ok : run N (seed N) moves = some u) :
    Covered u.now ∧ u.now.below (retained N (seed N) moves 0)
      (retained N (seed N) moves 1) = true := by
  have aux {s : State} {pre rest : List Move} {a b : Nat}
      (start : run N (seed N) pre = some s) (cover : Covered s.now)
      (arrow : s.now.below a b = true) (finish : run N s rest = some u) :
      Covered u.now ∧ u.now.below (retained N s rest a) (retained N s rest b) = true := by
    induction rest generalizing s pre a b with
    | nil =>
      cases finish
      exact ⟨cover, arrow⟩
    | cons m rest ih =>
      obtain ⟨v, stepOk, tail⟩ := Option.bind_eq_some_iff.mp finish
      have start' : run N (seed N) (pre ++ [m]) = some v := by
        rw [run_append, start]
        simp [run, stepOk]
      rw [retained, stepOk]
      refine ih start' ?_ ?_ tail
      · cases m with
        | draw _ _ => exact covered_draw stepOk
        | trip _ _ _ _ _ =>
          obtain ⟨d, rfl⟩ := travel_of_trip stepOk
          exact covered_trip d (saturated_run start) cover
      · cases m with
        | draw _ _ =>
          obtain ⟨_, _, hg⟩ := saturated_run start
          have bounds := arrow
          simp only [Board.below, hg, List.contains_iff_mem] at bounds
          exact (preserves_draw stepOk).below (down_bounds bounds).1 (down_bounds bounds).2 arrow
        | trip _ _ _ _ _ =>
          obtain ⟨d, rfl⟩ := travel_of_trip stepOk
          simp only [nextSlot, Travel.out, paste, List.length_append, List.length_map,
            Nat.add_sub_cancel]
          exact d.future_below (saturated_run start) arrow
  have arrow : (seed N).now.below 0 1 = true := by
    simp only [Board.below, seed, State.birth, List.contains_iff_mem, List.length_append,
      List.length_nil, List.length_cons]
    apply down_of_arrow (by decide) (by decide)
    exact List.mem_append_right _ (by decide)
  exact aux (pre := []) rfl (covered_birth _ _) arrow ok

/-- Eligibility for a draw, ignoring the controls. -/
def Base (b : Board) (i : Nat) : Prop := i < b.dots.length ∧ b.ceilings i ≠ []

theorem base_of_below (ok : run N (seed N) moves = some s)
    (lower : s.now.below x y = true) : Base s.now x := by
  obtain ⟨_, _, hg⟩ := saturated_run ok
  simp only [Board.below, hg, List.contains_iff_mem] at lower
  obtain ⟨hx, hy⟩ := down_bounds lower
  obtain ⟨r, hr, roof, path⟩ := (covered_run ok).1 y hy
  have below : s.now.below x r = true := by
    simp only [Board.below, hg, List.contains_iff_mem]
    rcases path with rfl | path
    · exact lower
    · simp only [Board.below, hg, List.contains_iff_mem] at path
      exact down_trans lower path
  have member : r ∈ s.now.ceilings x := by simp [Board.ceilings, hr, roof, below]
  exact ⟨hx, fun h ↦ List.not_mem_nil (h ▸ member)⟩

theorem seed_base (ok : run N (seed N) moves = some s) :
    Base s.now (retained N (seed N) moves 0) := base_of_below ok (covered_run ok).2

theorem Base.preserve (h : Base b a) (keep : Preserves b c) : Base c a := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h.2
  simp only [Board.ceilings, List.mem_filter, List.mem_range, Bool.and_eq_true] at hi
  obtain ⟨hi, roof, arrow⟩ := hi
  have old : c.isRoof i = true := by
    rw [Board.isRoof, keep.lookup (List.getElem?_eq_getElem hi)]
    rw [Board.isRoof, List.getElem?_eq_getElem hi] at roof
    exact roof
  have member : i ∈ c.ceilings a := by
    simp [Board.ceilings, Nat.lt_of_lt_of_le hi keep.width, old, keep.below h.1 hi arrow]
  exact ⟨Nat.lt_of_lt_of_le h.1 keep.width, fun eq ↦ List.not_mem_nil (eq ▸ member)⟩

private theorem ordinary (base : Base s.now a) (room : 1 < s.now.budget)
    (N k : Nat) (positive : 0 < k) :
    ∃ u, draw N s a k = some u ∧ u.now.budget = s.now.budget - 1 ∧
      u.now.pointer = s.now.pointer := by
  let first := { s with now := { s.now with budget := s.now.budget - 1 } }
  have ins : ∀ (v : State) (k x : Nat), (inserts N k x v).now.budget = v.now.budget ∧
      (inserts N k x v).now.pointer = v.now.pointer := by
    intro v k x
    induction k generalizing v x with
    | zero => exact ⟨rfl, rfl⟩
    | succ _ ih => exact ih (v.birth N (some x)) _
  have top : ∀ (v : State) (k : Nat), (roofs N k v).now.budget = v.now.budget ∧
      (roofs N k v).now.pointer = v.now.pointer := by
    intro v k
    induction k generalizing v with
    | zero => exact ⟨rfl, rfl⟩
    | succ _ ih => exact ih (v.birth N none)
  have hs := top (inserts N k a first) k
  refine ⟨roofs N k (inserts N k a first), ?_, hs.1.trans (ins first k a).1,
    hs.2.trans (ins first k a).2⟩
  have pos : 0 < s.now.budget := by omega
  have diff : s.now.budget ≠ 1 := by omega
  simp [draw, first, guard, positive, pos, diff, base.1, base.2]

/-- Padding uses no refill. In particular it leaves a set pointer unchanged. -/
theorem pad (base : Base s.now a) (budget : s.now.budget = k + 1) (N : Nat) :
    ∃ u, run N s (List.replicate k (.draw a 1)) = some u ∧ u.now.budget = 1 ∧
      u.now.pointer = s.now.pointer ∧ Preserves s.now u.now := by
  induction k generalizing s with
  | zero => exact ⟨s, rfl, budget, rfl, Preserves.refl _⟩
  | succ k ih =>
    obtain ⟨v, drawOk, count, pin⟩ := ordinary base (by omega) N 1 (by decide)
    have keep := preserves_draw drawOk
    obtain ⟨w, rest, left, ptr, later⟩ := ih (base.preserve keep) (by omega)
    exact ⟨w, by simp [List.replicate_succ, run, step, drawOk, rest], left, ptr.trans pin,
      keep.trans later⟩

/-- An unset pointer admits any eligible candidate. A set pointer requires descent. -/
def Allowed (b : Board) (x : Nat) : Prop := b.pointer.all (fun p ↦ b.below x p) = true

private theorem refill (base : Base s.now x) (pin : Allowed s.now x)
    (last : s.now.budget = 1) (N : Nat) :
    ∃ u, draw N s x 1 = some u ∧ u.now.budget = N ∧ u.now.pointer = some x := by
  let start := { s with now := { s.now with budget := N, pointer := some x } }
  refine ⟨(start.birth N (some x)).birth N none, ?_, rfl, rfl⟩
  unfold Allowed at pin
  simp [draw, guard, last, base.1, base.2, pin, start, roofs, inserts]

/-- Section 6.1. Pad at the actual retained seed base, refill at `x`, and draw the
pair for the pinned entry. The membership path `x < y` supplies the ceiling.
When a pointer is set the separate descent test is required. -/
theorem pin_candidate (ok : run N (seed N) moves = some s) (large : 1 < N)
    (positive : 0 < s.now.budget) (member : s.now.below x y = true)
    (pin : Allowed s.now x) :
    let a := retained N (seed N) moves 0
    let block := List.replicate (s.now.budget - 1) (.draw a 1) ++ [.draw x 1]
    ∃ u v, run N (seed N) (moves ++ block) = some u ∧
      u.now.budget = N ∧ u.now.pointer = some x ∧ Base u.now a ∧
      draw N u a 2 = some v ∧ v.now.budget = N - 1 ∧ v.now.pointer = some x ∧
      Preserves s.now u.now ∧ Preserves s.now v.now ∧
      run N (seed N) ((moves ++ block) ++ [.draw a 2]) = some v := by
  intro a block
  have seedOk : Base s.now a := seed_base ok
  obtain ⟨p, padding, one, ptr, keep⟩ :=
    pad (k := s.now.budget - 1) seedOk (by omega) N
  have descent : Allowed p.now x := by
    unfold Allowed at pin ⊢
    rw [ptr]
    cases h : s.now.pointer with
    | none => rfl
    | some i =>
      rw [h] at pin
      change s.now.below x i = true at pin
      obtain ⟨_, _, hg⟩ := saturated_run ok
      have bounds := pin
      simp only [Board.below, hg, List.contains_iff_mem] at bounds
      exact keep.below (down_bounds bounds).1 (down_bounds bounds).2 pin
  obtain ⟨u, refillOk, full, setPin⟩ :=
    refill ((base_of_below ok member).preserve keep) descent one N
  have before := keep.trans (preserves_draw refillOk)
  have base := seedOk.preserve before
  obtain ⟨v, pair, count, pointer⟩ := ordinary base (by omega) N 2 (by decide)
  have reached : run N (seed N) (moves ++ block) = some u := by
    rw [run_append, ok]
    simp only [block, Option.bind_some, run_append, padding, run, step, refillOk]
  refine ⟨u, v, reached, full, setPin, base, pair, by omega, pointer.trans setPin, before,
    before.trans (preserves_draw pair), ?_⟩
  rw [run_append, reached]
  simp [run, step, pair]

end TimeTravelZF.Game.Regularity
