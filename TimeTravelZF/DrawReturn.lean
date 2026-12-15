import TimeTravelZF.ConcreteReturn

/-!
# Returning to a pair of roofs after an arbitrary suffix

A successful replay determines a slot for every original occurrence. On draws
the slot stays put, and on trips it moves into the future summand. This supplies
a concrete key independently of any later credit test.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game

variable {s u v : State} {N x k j : Nat} {f g : Nat → Nat} {moves : List Move}

/-- A specific retained copy with all old archive lookups unchanged. -/
structure Retains (s u : State) (f : Nat → Nat) : Prop where
  dots : Copy s.now.dots u.now.dots f
  page : ∀ {i : Nat} {p : Board}, s.archive[i]? = some p → u.archive[i]? = some p

theorem Retains.refl (s : State) : Retains s s id :=
  ⟨⟨fun h ↦ h, fun {i d} h ↦ ⟨d, h, rfl, rfl, by simp⟩⟩, fun h ↦ h⟩

theorem Retains.comp (first : Retains s u f) (last : Retains u v g) :
    Retains s v (g ∘ f) :=
  ⟨first.dots.comp last.dots, fun h ↦ last.page (first.page h)⟩

private theorem lookup_append {α : Type} {l : List α} {i : Nat} {d : α} (r : List α)
    (h : l[i]? = some d) : (l ++ r)[i]? = some d := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

private theorem retain_birth (s : State) (N : Nat) (base : Option Nat) :
    Retains s (s.birth N base) id :=
  ⟨Copy.left _ _, fun h ↦ lookup_append _ h⟩

private theorem retain_inserts (s : State) (N k x : Nat) : Retains s (inserts N k x s) id := by
  induction k generalizing s x with
  | zero => exact Retains.refl s
  | succ _ ih => exact (retain_birth s N (some x)).comp (ih _ _)

private theorem retain_roofs (s : State) (N k : Nat) : Retains s (roofs N k s) id := by
  induction k generalizing s with
  | zero => exact Retains.refl s
  | succ _ ih => exact (retain_birth s N none).comp (ih _)

private theorem retain_draw (ok : draw N s x k = some u) : Retains s u id := by
  simp only [draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  let start := { s with now := { s.now with
    budget := if s.now.budget == 1 then N else s.now.budget - 1
    pointer := if s.now.budget == 1 then some x else s.now.pointer } }
  have controls : Retains s start id := ⟨(Retains.refl s).dots, fun h ↦ h⟩
  exact (controls.comp (retain_inserts start N k x)).comp (retain_roofs _ N k)

/-- A trip adds exactly the width of the restored board to every future slot. -/
def nextSlot (s u : State) : Move → Nat → Nat
  | .draw _ _ => id
  | .trip _ _ _ _ _ => (u.now.dots.length - s.now.dots.length + ·)

theorem retain_step {m : Move} (ok : step N s m = some u) : Retains s u (nextSlot s u m) := by
  cases m with
  | draw x k => exact retain_draw ok
  | trip x z y t j =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [tripBoard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
    obtain ⟨key, _, _, _, _, _, _, _, _, _, past, _, _, _, _, _, _, _, rfl⟩ := hb
    refine ⟨?_, fun h ↦ h⟩
    simp only [nextSlot, paste, List.length_append, List.length_map, Nat.add_sub_cancel]
    exact Copy.right past.dots s.now.dots (key.credit - 1)

/-- Follow the original individual through the successful part of a replay. -/
def retained (N : Nat) (s : State) : List Move → Nat → Nat
  | [] => id
  | m :: rest =>
    match step N s m with
    | none => id
    | some u => retained N u rest ∘ nextSlot s u m

theorem retain_run (ok : run N s moves = some u) : Retains s u (retained N s moves) := by
  induction moves generalizing s with
  | nil =>
    cases ok
    exact Retains.refl _
  | cons m rest ih =>
    obtain ⟨v, hstep, restOk⟩ := Option.bind_eq_some_iff.mp ok
    rw [retained, hstep]
    exact (retain_step hstep).comp (ih restOk)

/-- The saved page includes the first roof at slot `j`. Its history excludes itself,
whereas the next roof remembers it in precisely that slot. -/
theorem Retains.roofPair (keep : Retains ((s.birth N none).birth N none) u f)
    (width : s.now.dots.length = j) :
    ∃ d : Travel u N (f j) (f (j + 1)) (f j) (f (j + 1)) j,
      d.image = f j ∧ d.past = (s.birth N none).now ∧ d.pivot.hist = List.range j ∧
      d.mark.hist = (List.range (j + 1)).map f := by
  let p := s.birth N none
  let pivot : Dot := ⟨true, s.archive.length, N, List.range j⟩
  let next : Dot := ⟨true, p.archive.length, N, List.range (j + 1)⟩
  have pwidth : p.now.dots.length = j + 1 := by simp [p, State.birth, width]
  have pivotAt : p.now.dots[j]? = some pivot := by
    subst j
    simp [p, State.birth, pivot]
  have first : (p.birth N none).now.dots[j]? = some pivot := lookup_append _ pivotAt
  have last : (p.birth N none).now.dots[j + 1]? = some next := by
    change (p.now.dots ++ [⟨true, p.archive.length, N, List.range p.now.dots.length⟩])[j + 1]? = _
    rw [List.getElem?_append_right (by omega), pwidth, Nat.sub_self]
    rfl
  obtain ⟨Y, hy, _, yr, yh⟩ := keep.dots.lookup first
  obtain ⟨T, ht, tt, tr, th⟩ := keep.dots.lookup last
  change Y.roof = true at yr
  change T.roof = true at tr
  change T.hist = (List.range (j + 1)).map f at th
  have pair : companion (f j) Y T = true := by
    apply (companion_iff _ _ _).mpr
    refine ⟨tr, ?_⟩
    intro v
    simp [th, yh, pivot, List.range_succ]
  have page : u.archive[T.tick]? = some p.now := by
    apply keep.page
    rw [tt]
    change (p.archive ++ [p.now])[p.archive.length]? = some p.now
    simp
  have image : T.hist[j]? = some (f j) := by
    rw [th, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self _)]
    rfl
  exact ⟨⟨Y, T, Y, T, p.now, pivot, f j, hy, ht, hy, ht, pair, yr, pair,
    page, pivotAt, image, rfl⟩, rfl, rfl, rfl, th⟩

/-- The intermediate state of a size-two draw, after updating the controls
and inserting the two interior dots, immediately before drawing the roofs. -/
def beforeRoofs (N : Nat) (s : State) (x : Nat) : State :=
  let start := { s with now := { s.now with
    budget := if s.now.budget == 1 then N else s.now.budget - 1
    pointer := if s.now.budget == 1 then some x else s.now.pointer } }
  inserts N 2 x start

theorem draw_two_eq (ok : draw N s x 2 = some u) :
    u = ((beforeRoofs N s x).birth N none).birth N none := by
  simp only [draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  rfl

theorem beforeRoofs_length (N : Nat) (s : State) (x : Nat) :
    (beforeRoofs N s x).now.dots.length = s.now.dots.length + 2 := by
  simp [beforeRoofs, inserts, State.birth]

/-- The executable draw and the suffix determine all fields of the proposed trip.
This conclusion is independent of the remaining credit. -/
theorem draw_pair (drawOk : draw N s x 2 = some u) (later : run N u moves = some v) :
    let j := s.now.dots.length + 2
    let f := retained N u moves
    ∃ d : Travel v N (f j) (f (j + 1)) (f j) (f (j + 1)) j,
      d.image = f j ∧ d.past = ((beforeRoofs N s x).birth N none).now ∧
      d.pivot.hist = List.range j ∧ d.mark.hist = (List.range (j + 1)).map f := by
  have h := retain_run later
  generalize hf : retained N u moves = f at h ⊢
  rw [draw_two_eq drawOk] at h
  exact h.roofPair (beforeRoofs_length N s x)

/-- Lemma 3.1 for an actual size-two draw followed by any successful suffix.
Only the retained first roof pays for the trip. The saved controls are exactly
the controls set by this draw, regardless of intervening refills and trips. -/
theorem return_after_draw {pre : List Move} (start : run N (seed N) pre = some s)
    (drawOk : draw N s x 2 = some u) (later : run N u moves = some v) :
    let j := s.now.dots.length + 2
    let f := retained N u moves
    ∃ d : Travel v N (f j) (f (j + 1)) (f j) (f (j + 1)) j,
      d.image = f j ∧ d.past = ((beforeRoofs N s x).birth N none).now ∧
      d.out.now.budget = (if s.now.budget == 1 then N else s.now.budget - 1) ∧
      d.out.now.pointer = (if s.now.budget == 1 then some x else s.now.pointer) ∧
      ∀ r, r + 1 ≤ d.key.credit →
        run N (seed N) ((pre ++ .draw x 2 :: moves) ++
          [.trip (f j) (f (j + 1)) (f j) (f (j + 1)) j]) = some d.out ∧
        (∀ i, i < j → d.out.now.same i (d.shift (f i)) = true) ∧
        (∀ {i w}, i < j → v.now.same (f i) w = true → d.out.now.same i (d.shift w) = true) ∧
        (∀ {i p}, v.now.dots[i]? = some p → ∃ q, d.out.now.dots[d.shift i]? = some q ∧
          min p.credit r ≤ q.credit) := by
  intro j f
  obtain ⟨d, image, saved, hist, mark⟩ := draw_pair drawOk later
  have ok : run N (seed N) (pre ++ .draw x 2 :: moves) = some v := by
    rw [run_append, start]
    simp only [Option.bind_some, run, step, drawOk, later]
  refine ⟨d, image, saved, ?_, ?_, ?_⟩
  · change d.past.budget = _
    rw [saved]
    rfl
  · change d.past.pointer = _
    rw [saved]
    rfl
  intro r funds
  obtain ⟨success, matched⟩ := d.oneReturn ok image funds
  have coord {i} (hi : i < j) : d.mark.hist[i]? = some (f i) := by
    rw [mark, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_lt hi)]
    rfl
  have matchAt {i w} (hi : i < j) (hw : v.now.same (f i) w = true) :
      d.out.now.same i (d.shift w) = true :=
    matched (by rw [hist]; exact List.mem_range.mpr hi) (coord hi) hw
  refine ⟨success, ?_, matchAt, (d.credits funds).2.2⟩
  intro i hi
  have img := (recorded_run ok).now.image (List.mem_of_getElem? d.markAt) d.page
  obtain ⟨_, _, _, h, _⟩ := img.coord (coord hi)
  exact matchAt hi ((saturated_run ok).refl (List.getElem?_eq_some_iff.mp h).choose)

end TimeTravelZF.Game
