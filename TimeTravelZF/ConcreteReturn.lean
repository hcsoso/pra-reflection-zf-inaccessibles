import TimeTravelZF.Archive

/-!
# Returns on the executable board

A trip reads its key, companion, mark and pivot from the two boards. We verify
the move in the replay and show how the two zips in `paste` match the supplied
parameters and the member of a sealed value. All indices refer to actual slots.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game

open Dots (Graph Edges)
open GraphFacts

variable {s u : State} {b : Board} {N x z y t j i k v w a r : Nat} {moves : List Move}

/-- The relation on the current board can be used transitively when checking a trip. -/
def Board.Saturated (b : Board) : Prop :=
  ∃ glue down, b.graph = Graph.saturate b.dots.length glue down

theorem Board.Saturated.refl (h : b.Saturated) (hi : i < b.dots.length) : b.same i i = true := by
  obtain ⟨_, _, eq⟩ := h
  rw [Board.same, eq, List.contains_iff_mem]
  exact same_refl hi

theorem Board.Saturated.trans (h : b.Saturated) (ij : b.same i j = true)
    (jk : b.same j k = true) : b.same i k = true := by
  obtain ⟨_, _, eq⟩ := h
  simp only [Board.same, eq, List.contains_iff_mem] at ij jk ⊢
  exact same_trans ij jk

private theorem saturated_birth (s : State) (N : Nat) (base : Option Nat) :
    (s.birth N base).now.Saturated := by
  simp only [Board.Saturated, State.birth, List.length_append, List.length_cons, List.length_nil]
  exact ⟨_, _, rfl⟩

private theorem saturated_roofs (h : s.now.Saturated) (N k : Nat) :
    (roofs N k s).now.Saturated := by
  induction k generalizing s with
  | zero => exact h
  | succ _ ih => exact ih (saturated_birth s N none)

private theorem saturated_inserts (h : s.now.Saturated) (N k x : Nat) :
    (inserts N k x s).now.Saturated := by
  induction k generalizing s x with
  | zero => exact h
  | succ _ ih => exact ih (saturated_birth s N (some x)) _

private theorem saturated_step {m : Move} (h : s.now.Saturated) (ok : step N s m = some u) :
    u.now.Saturated := by
  cases m with
  | draw x k =>
    simp only [step, draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    apply saturated_roofs
    apply saturated_inserts
    exact h
  | trip x z y t j =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [tripBoard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hb
    simp only [Board.Saturated, paste, List.length_append, List.length_map]
    exact ⟨_, _, rfl⟩

theorem saturated_run (ok : run N (seed N) moves = some s) : s.now.Saturated := by
  have aux {u : State} {history : List Move} (h : u.now.Saturated)
      (ok : run N u history = some s) : s.now.Saturated := by
    induction history generalizing u with
    | nil =>
      cases ok
      exact h
    | cons _ _ ih =>
      obtain ⟨v, stepOk, rest⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (saturated_step h stepOk) rest
  exact aux (u := seed N) (saturated_birth _ _ _) ok

private theorem bound {α : Type} {l : List α} {d : α} (h : l[i]? = some d) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).choose

/-- The data of a proposed return, leaving the key credit and point test open.
The two marks can have zero credit. -/
structure Travel (s : State) (N x z y t j : Nat) where
  key : Dot
  upper : Dot
  first : Dot
  mark : Dot
  past : Board
  pivot : Dot
  image : Nat
  keyAt : s.now.dots[x]? = some key
  upperAt : s.now.dots[z]? = some upper
  firstAt : s.now.dots[y]? = some first
  markAt : s.now.dots[t]? = some mark
  pair : companion x key upper = true
  roof : first.roof = true
  markPair : companion y first mark = true
  page : s.archive[mark.tick]? = some past
  pivotAt : past.dots[j]? = some pivot
  imageAt : mark.hist[j]? = some image
  full : pivot.credit = N

namespace Travel

variable (d : Travel s N x z y t j)

/-- The predicted state after the trip, with the original archive. -/
def out : State := ⟨s.archive, paste d.past s.now d.key d.mark d.pivot j z⟩

/-- The future inclusion. The past inclusion is the identity on slot numbers. -/
def shift (i : Nat) : Nat := d.past.dots.length + i

theorem execute (funds : 0 < d.key.credit) (hit : s.now.same d.image x = true) :
    trip N s x z y t j = some d.out := by
  simp [trip, tripBoard, d.keyAt, d.upperAt, d.firstAt, d.markAt, d.pair, d.roof, d.markPair,
    d.page, d.pivotAt, d.imageAt, funds, d.full, hit, guard, out]

theorem replay (ok : run N (seed N) moves = some s) (funds : 0 < d.key.credit)
    (hit : s.now.same d.image x = true) :
    run N (seed N) (moves ++ [.trip x z y t j]) = some d.out := by
  rw [run_append, ok]
  simp [run, step, d.execute funds hit]

theorem past_lookup {p : Dot} (h : d.past.dots[i]? = some p) :
    d.out.now.dots[i]? = some p := by
  simp only [out, paste, List.getElem?_append_left (bound h), h]

theorem future_lookup {p : Dot} (h : s.now.dots[i]? = some p) :
    d.out.now.dots[d.shift i]? =
      some (p.carry d.past.dots.length (d.key.credit - 1)) := by
  simp only [out, paste, shift, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_map, h, Option.map_some]

theorem copies : Copy d.past.dots d.out.now.dots id ∧ Copy s.now.dots d.out.now.dots d.shift :=
  ⟨Copy.left _ _, Copy.right _ _ _⟩

/-- The exact restored credit and the lower bound for an arbitrary carried occurrence. -/
theorem credits (funds : r + 1 ≤ d.key.credit) :
    d.out.now.dots[j]? = some d.pivot ∧ d.pivot.credit = N ∧
    ∀ {i p}, s.now.dots[i]? = some p → ∃ q, d.out.now.dots[d.shift i]? = some q ∧
      min p.credit r ≤ q.credit := by
  refine ⟨d.past_lookup d.pivotAt, d.full, ?_⟩
  intro i p hp
  refine ⟨_, d.future_lookup hp, ?_⟩
  change min p.credit r ≤ min p.credit (d.key.credit - 1)
  omega

theorem future_same (record : s.Recorded) (eq : s.now.same i k = true) :
    d.out.now.same (d.shift i) (d.shift k) = true := by
  have member : (i, k) ∈ s.now.graph.same := List.contains_iff_mem.mp eq
  obtain ⟨_, _, hi, hk, _⟩ := record.now.same member
  simp only [out, paste, Board.same, shift, List.contains_iff_mem]
  apply same_of_glue (Nat.add_lt_add_left (bound hi) _) (Nat.add_lt_add_left (bound hk) _)
  simp only [List.mem_append]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨(i, k), member, rfl⟩)))

theorem past_same (record : s.Recorded) (eq : d.past.same i k = true) :
    d.out.now.same i k = true := by
  have member : (i, k) ∈ d.past.graph.same := List.contains_iff_mem.mp eq
  obtain ⟨_, _, hi, hk, _⟩ := (record.saved (List.mem_of_getElem? d.page)).same member
  simp only [out, paste, Board.same, List.contains_iff_mem]
  apply same_of_glue (Nat.lt_of_lt_of_le (bound hi) (Nat.le_add_right _ _))
    (Nat.lt_of_lt_of_le (bound hk) (Nat.le_add_right _ _))
  simp only [List.mem_append]
  exact .inl (.inl (.inl member))

theorem past_below (hi : i < d.past.dots.length) (hk : k < d.past.dots.length)
    (edge : d.past.below i k = true) : d.out.now.below i k = true := by
  simp only [out, paste, Board.below, List.contains_iff_mem] at edge ⊢
  apply down_of_arrow (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))
  exact List.mem_append_left _ (List.mem_append_left _ edge)

theorem future_below (h : s.now.Saturated) (edge : s.now.below i k = true) :
    d.out.now.below (d.shift i) (d.shift k) = true := by
  have member : (i, k) ∈ s.now.graph.down := List.contains_iff_mem.mp edge
  have bounds : i < s.now.dots.length ∧ k < s.now.dots.length := by
    obtain ⟨_, _, hg⟩ := h
    rw [hg] at member
    exact down_bounds member
  simp only [out, paste, Board.below, shift, List.contains_iff_mem]
  apply down_of_arrow (Nat.add_lt_add_left bounds.1 _) (Nat.add_lt_add_left bounds.2 _)
  exact List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨(i, k), member, rfl⟩))

theorem bridge (ha : a < d.past.dots.length) :
    d.out.now.below a (d.shift z) = true := by
  simp only [out, paste, Board.below, shift, List.contains_iff_mem]
  apply down_of_arrow (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))
    (Nat.add_lt_add_left (bound d.upperAt) _)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)

/-- No order assumption on the restored witness relative to the pivot is needed. -/
theorem bridge_to (record : s.Recorded) (ha : a < d.past.dots.length)
    (eq : s.now.same z v = true) : d.out.now.below a (d.shift v) = true := by
  have arrow := d.bridge ha
  have right := d.future_same record eq
  simp only [out, paste, Board.below, Board.same, List.contains_iff_mem] at arrow right ⊢
  exact same_down_same (same_refl (down_bounds arrow).1) arrow right

/-- A lower slot is matched by (7), even with a different representative on the right. -/
theorem match_lower (record : s.Recorded) (lower : d.past.below a j = true)
    (coord : d.mark.hist[a]? = some w) (eq : s.now.same w v = true) :
    d.out.now.same a (d.shift v) = true := by
  have h := record.now.image (List.mem_of_getElem? d.markAt) d.page
  obtain ⟨_, _, ha, hw, _⟩ := h.coord coord
  have right := d.future_same record eq
  simp only [out, paste, Board.same, List.contains_iff_mem] at right ⊢
  refine same_trans ?_ right
  apply same_of_glue (Nat.lt_of_lt_of_le (bound ha) (Nat.le_add_right _ _))
    (Nat.add_lt_add_left (bound hw) _)
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨(a, w), List.mem_filter.mpr ⟨?_, lower⟩, rfl⟩
  exact List.mem_iff_getElem?.mpr ⟨a, List.getElem?_zip_eq_some.mpr
    ⟨List.getElem?_range (bound ha), coord⟩⟩

/-- The two histories in (6) are indexed by the very same saved board. -/
theorem common (record : s.Recorded) (hit : s.now.same d.image x = true) :
    d.pivot.tick = d.key.tick ∧ ∃ p, s.archive[d.pivot.tick]? = some p ∧
      PageImage p.dots d.past.dots d.pivot.hist ∧ PageImage p.dots s.now.dots d.key.hist :=
  record.now.common_page (record.saved (List.mem_of_getElem? d.page)) d.keyAt
    (List.mem_of_getElem? d.markAt) d.page d.pivotAt d.imageAt hit

/-- Match an arbitrary parameter by (6). The live representative need not be
the one stored in the key history. -/
theorem match_coordinate (record : s.Recorded) (hit : s.now.same d.image x = true)
    (coord : d.key.hist[i]? = some w) (eq : s.now.same w v = true) :
    ∃ a, d.pivot.hist[i]? = some a ∧ d.out.now.same a (d.shift v) = true := by
  obtain ⟨_, p, _, hp, hk⟩ := d.common record hit
  obtain ⟨_, _, hi, hw, _⟩ := hk.coord coord
  obtain ⟨f, hf, history⟩ := hp
  obtain ⟨_, ha, _⟩ := hf.lookup hi
  have past : d.pivot.hist[i]? = some (f i) := by
    rw [history, List.getElem?_map, List.getElem?_range (bound hi)]
    rfl
  refine ⟨f i, past, ?_⟩
  have right := d.future_same record eq
  simp only [out, paste, Board.same, List.contains_iff_mem] at right ⊢
  refine same_trans ?_ right
  apply same_of_glue (Nat.lt_of_lt_of_le (bound ha) (Nat.le_add_right _ _))
    (Nat.add_lt_add_left (bound hw) _)
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨past, ?_⟩⟩
  rw [List.getElem?_map, coord]
  rfl

/-- Section 5.1, opening (8). The independently funded key may be any representative
of the target. The output matches the member and every designated parameter and
retains grade `r + 1` for the denial. -/
theorem openSeal {target : Nat} (ok : run N (seed N) moves = some s)
    (funds : r + 2 ≤ d.key.credit) (image : s.now.same d.image target = true)
    (sameKey : s.now.same target x = true) (lower : d.past.below a j = true)
    (memberAt : d.mark.hist[a]? = some w) (member : s.now.same w v = true) :
    run N (seed N) (moves ++ [.trip x z y t j]) = some d.out ∧
    d.pivot.tick = d.key.tick ∧ d.out.now.same a (d.shift v) = true ∧
    (∀ {i b u : Nat}, d.key.hist[i]? = some b → s.now.same b u = true →
      ∃ c, d.pivot.hist[i]? = some c ∧ d.out.now.same c (d.shift u) = true) ∧
    (∀ {i p}, s.now.dots[i]? = some p → ∃ q, d.out.now.dots[d.shift i]? = some q ∧
      min p.credit (r + 1) ≤ q.credit) := by
  have record := recorded_run ok
  have hit := (saturated_run ok).trans image sameKey
  exact ⟨d.replay ok (by omega) hit, (d.common record hit).1,
    d.match_lower record lower memberAt member,
    fun coord eq ↦ d.match_coordinate record hit coord eq, (d.credits (r := r + 1) funds).2.2⟩

/-- Lemma 3.1 when the key is the first roof of the pair and the image of the
pivot is that individual. Commutation identifies its entire prior history. -/
theorem oneReturn (pair : Travel s N x z x z j) (ok : run N (seed N) moves = some s)
    (copy : pair.image = x) (funds : r + 1 ≤ pair.key.credit) :
    run N (seed N) (moves ++ [.trip x z x z j]) = some pair.out ∧
    ∀ {a w v}, a ∈ pair.pivot.hist → pair.mark.hist[a]? = some w → s.now.same w v = true →
      pair.out.now.same a (pair.shift v) = true := by
  have record := recorded_run ok
  have hit : s.now.same pair.image x = true := by
    rw [copy]
    exact (saturated_run ok).refl (bound pair.keyAt)
  refine ⟨pair.replay ok (by omega) hit, ?_⟩
  intro a w v ha hw eq
  obtain ⟨f, hf, hlist⟩ := record.now.image (List.mem_of_getElem? pair.markAt) pair.page
  have mapping {i k : Nat} (hi : pair.mark.hist[i]? = some k) : f i = k := by
    rw [hlist] at hi
    have lt := bound hi
    rw [List.length_map, List.length_range] at lt
    rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.some.injEq] at hi
    exact hi
  obtain ⟨p, hp, _, _, nested⟩ := hf.lookup pair.pivotAt
  rw [mapping pair.imageAt, copy] at hp
  have hk : pair.key.hist = pair.pivot.hist.map f := by
    rw [← Option.some.inj (hp.symm.trans pair.keyAt)]
    exact nested
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  have coord : pair.key.hist[i]? = some w := by
    rw [hk, List.getElem?_map, hi, Option.map_some, mapping hw]
  obtain ⟨u, hu, matchPoint⟩ := pair.match_coordinate record hit coord eq
  cases Option.some.inj (hu.symm.trans hi)
  exact matchPoint

/-- Section 5.1, the other challenge. A new `u` below the current representative
of the object is carried below the restored copy. Only the object must precede
the first roof. No occurrence of `u` on the saved page is required. -/
theorem return_below (pair : Travel s N x z x z j) (ok : run N (seed N) moves = some s)
    (copy : pair.image = x) (funds : r + 1 ≤ pair.key.credit)
    (early : a ∈ pair.pivot.hist) (coord : pair.mark.hist[a]? = some w)
    (eq : s.now.same w v = true) (lower : s.now.below i v = true) :
    run N (seed N) (moves ++ [.trip x z x z j]) = some pair.out ∧
    pair.out.now.same a (pair.shift v) = true ∧ pair.out.now.below (pair.shift i) a = true := by
  obtain ⟨success, matchAll⟩ := pair.oneReturn ok copy funds
  have matched := matchAll early coord eq
  have path := pair.future_below (saturated_run ok) lower
  refine ⟨success, matched, ?_⟩
  simp only [out, paste, Board.below, Board.same, List.contains_iff_mem] at matched path ⊢
  exact same_down_same (same_refl (down_bounds path).1) path (same_symm matched)

/-- Section 5.2, the second trip. An arbitrary restored witness lies below the
future companion, while the argument is matched by (7) and parameters by (6). -/
theorem collect {witness q : Nat} (ok : run N (seed N) moves = some s)
    (copy : d.image = x) (funds : r + 2 ≤ d.key.credit)
    (valid : witness < d.past.dots.length) (companionEq : s.now.same z q = true)
    (lower : d.past.below a j = true) (coord : d.mark.hist[a]? = some w)
    (arg : s.now.same w v = true) :
    run N (seed N) (moves ++ [.trip x z y t j]) = some d.out ∧
    d.out.now.below witness (d.shift q) = true ∧ d.out.now.same a (d.shift v) = true ∧
    (∀ {i b u : Nat}, d.key.hist[i]? = some b → s.now.same b u = true →
      ∃ c, d.pivot.hist[i]? = some c ∧ d.out.now.same c (d.shift u) = true) ∧
    (∀ {i p}, s.now.dots[i]? = some p → ∃ e, d.out.now.dots[d.shift i]? = some e ∧
      min p.credit (r + 1) ≤ e.credit) := by
  have sameKey := (saturated_run ok).refl (bound d.keyAt)
  have hit : s.now.same d.image x = true := by rw [copy]; exact sameKey
  obtain ⟨success, _, matched, parameters, credit⟩ :=
    d.openSeal ok funds hit sameKey lower coord arg
  exact ⟨success, d.bridge_to (recorded_run ok) valid companionEq, matched, parameters, credit⟩

end Travel

end TimeTravelZF.Game
