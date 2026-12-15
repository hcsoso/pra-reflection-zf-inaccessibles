import TimeTravelZF.Regularity

/-!
# The single draw for numerical minimum

Number the roofs from zero in a batch. The mark of pair `j` is roof `j + 1`,
so its page contains the entire prefix through roof `j` at the original credits.
A return to this page restores both members of every earlier pair.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game.Minimum

open Regularity

variable {N i j k x n : Nat} {s b u v : State} {f : Nat → Nat} {moves : List Move}

/-- The state just before the first roof of a size `k + 2` draw. -/
def start (N : Nat) (s : State) (x k : Nat) : State :=
  let first := { s with now := { s.now with
    budget := if s.now.budget == 1 then N else s.now.budget - 1
    pointer := if s.now.budget == 1 then some x else s.now.pointer } }
  inserts N (k + 2) x first

theorem draw_eq (ok : draw N s x (k + 2) = some u) :
    u = roofs N (k + 2) (start N s x k) := by
  simp only [draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  rfl

/-- The original slot of roof `j`, given the state just before the roofs. -/
def slot (b : State) (j : Nat) : Nat := b.now.dots.length + j

theorem start_slot (N : Nat) (s : State) (x k j : Nat) :
    slot (start N s x k) j = s.now.dots.length + (k + 2) + j := by
  have width (s : State) (k x : Nat) :
      (inserts N k x s).now.dots.length = s.now.dots.length + k := by
    induction k generalizing s x with
    | zero => rfl
    | succ k ih =>
      rw [inserts, ih]
      simp [State.birth]
      omega
  unfold slot start
  rw [width]

theorem roofs_succ (N j : Nat) (b : State) :
    roofs N (j + 1) b = (roofs N j b).birth N none := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih => exact ih (b.birth N none)

theorem roofs_width (N j : Nat) (b : State) :
    (roofs N j b).now.dots.length = slot b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [roofs_succ]; simp [State.birth, ih, slot, Nat.add_assoc]

/-- All original slots and credit values are intact, as are the saved pages. -/
structure Intact (b v : State) : Prop where
  keep : Retains b v id
  old : Preserves b.now v.now

theorem Intact.trans (h : Intact b u) (g : Intact u v) : Intact b v :=
  ⟨h.keep.comp g.keep, h.old.trans g.old⟩

private theorem intact_birth (b : State) (N : Nat) (base : Option Nat) :
    Intact b (b.birth N base) := by
  refine ⟨⟨Copy.left _ _, ?_⟩, preserves_birth b N base⟩
  intro i p h
  simp only [State.birth, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

/-- The earlier roofs, their credits and all old references survive later births. -/
theorem intact_roofs (N : Nat) (b : State) (le : i ≤ n) :
    Intact (roofs N i b) (roofs N n b) := by
  induction le with
  | refl => exact ⟨Retains.refl _, Preserves.refl _⟩
  | step _ ih =>
    rw [roofs_succ]
    exact ih.trans (intact_birth _ _ _)

/-- Data that remain meaningful even if the active key loses all its credit. -/
structure Pair (N : Nat) (b v : State) (j : Nat) (f : Nat → Nat) where
  travel : Travel v N (f (slot b j)) (f (slot b j + 1)) (f (slot b j)) (f (slot b j + 1))
    (slot b j)
  image : travel.image = f (slot b j)
  page : travel.past = (roofs N (j + 1) b).now
  hist : travel.pivot.hist = List.range (slot b j)
  mark : travel.mark.hist = (List.range (slot b j + 1)).map f
  archive : ∀ {i : Nat} {p : Board}, (roofs N (j + 1) b).archive[i]? = some p →
    v.archive[i]? = some p

/-- A pair can occur anywhere within the retained batch. -/
theorem pair_of_retained (keep : Retains (roofs N n b) v f) (bounds : j + 2 ≤ n) :
    Nonempty (Pair N b v j f) := by
  have earlier : Retains (roofs N (j + 2) b) v f :=
    (intact_roofs N b bounds).keep.comp keep
  have pageCopy := (intact_roofs (i := j + 1) (n := n) N b (by omega)).keep.comp keep
  rw [roofs_succ N (j + 1), roofs_succ N j] at earlier
  obtain ⟨d, image, page, hist, mark⟩ := earlier.roofPair (roofs_width N j b)
  rw [← roofs_succ] at page
  exact ⟨⟨d, image, page, hist, mark, fun h ↦ pageCopy.page h⟩⟩

/-- The arbitrary suffix determines the two live slots, before testing their credits. -/
theorem draw_pair (drawOk : draw N s x (k + 2) = some u) (later : run N u moves = some v)
    (le : j ≤ k) : Nonempty (Pair N (start N s x k) v j (retained N u moves)) := by
  have keep : Retains (roofs N (k + 2) (start N s x k)) v (retained N u moves) := by
    rw [← draw_eq drawOk]
    exact retain_run later
  exact pair_of_retained keep (by omega)

/-- If the whole prefix is unaltered, the key is the full pivot on its saved page.
The equality here concerns individual data, not merely point equivalence. -/
theorem pair_of_intact (copy : Intact (roofs N n b) v) (bounds : j + 2 ≤ n) :
    ∃ p : Pair N b v j id, p.travel.key = p.travel.pivot ∧ p.travel.key.credit = N := by
  obtain ⟨p⟩ := pair_of_retained copy.keep bounds
  have fromPage := (intact_roofs (i := j + 1) (n := n) N b (by omega)).trans copy
  have pivotAt := p.travel.pivotAt
  rw [p.page] at pivotAt
  have eq := Option.some.inj (p.travel.keyAt.symm.trans (fromPage.old.lookup pivotAt))
  exact ⟨p, eq, eq ▸ p.travel.full⟩

theorem fresh_pair (drawOk : draw N s x (k + 2) = some u) (le : j ≤ k) :
    ∃ p : Pair N (start N s x k) u j id, p.travel.key.credit = N := by
  have copy : Intact (roofs N (k + 2) (start N s x k)) u := by
    rw [← draw_eq drawOk]
    exact ⟨Retains.refl _, Preserves.refl _⟩
  obtain ⟨p, _, full⟩ := pair_of_intact (j := j) copy (by omega)
  exact ⟨p, full⟩

namespace Pair

variable (p : Pair N b v j f)

/-- The move verified by the stored pair. -/
def move : Move :=
  .trip (f (slot b j)) (f (slot b j + 1)) (f (slot b j)) (f (slot b j + 1)) (slot b j)

theorem replay (ok : run N (seed N) moves = some v) (funds : 0 < p.travel.key.credit) :
    run N (seed N) (moves ++ [move (b := b) (j := j) (f := f)]) = some p.travel.out := by
  have hit : v.now.same p.travel.image (f (slot b j)) = true := by
    rw [p.image]
    exact (saturated_run ok).refl (List.getElem?_eq_some_iff.mp p.travel.keyAt).choose
  exact p.travel.replay ok funds hit

/-- The entire prefix through `j` is present on the past side, with the saved controls
and all references intact. The value supplied by the current call can arrive separately. -/
theorem restored (ok : run N (seed N) moves = some v) :
    Intact (roofs N (j + 1) b) p.travel.out ∧
    p.travel.out.now.budget = (roofs N (j + 1) b).now.budget ∧
    p.travel.out.now.pointer = (roofs N (j + 1) b).now.pointer := by
  refine ⟨⟨⟨?_, fun h ↦ p.archive h⟩, ?_⟩, ?_, ?_⟩
  · rw [← p.page]
    exact p.travel.copies.1
  · rw [← p.page]
    refine ⟨?_, fun h ↦ p.travel.past_lookup h, fun hi hk h ↦ p.travel.past_below hi hk h,
      fun _ _ h ↦ p.travel.past_same (recorded_run ok) h⟩
    simp [Travel.out, paste]
  · rw [← p.page]
    rfl
  · rw [← p.page]
    rfl

/-- Earlier pairs are recovered on the restored side, even though a future copy of
each of the same individuals may have entirely different credit. -/
theorem recover (ok : run N (seed N) moves = some v) (lt : i < j) :
    ∃ q : Pair N b p.travel.out i id, q.travel.key = q.travel.pivot ∧ q.travel.key.credit = N :=
  pair_of_intact (p.restored ok).1 (by omega)

/-- For each smaller candidate the newly recovered pair can pay for another trip.
At zero the strict decrease premise is impossible. -/
theorem next (ok : run N (seed N) moves = some v) (positive : 0 < N)
    (funds : 0 < p.travel.key.credit) (lt : i < j) :
    ∃ q : Pair N b p.travel.out i id, q.travel.key.credit = N ∧
      run N (seed N) ((moves ++ [move (b := b) (j := j) (f := f)]) ++
        [move (b := b) (j := i) (f := id)]) = some q.travel.out := by
  obtain ⟨q, _, full⟩ := p.recover ok lt
  exact ⟨q, full, q.replay (p.replay ok funds) (by rw [full]; exact positive)⟩

/-- A call can also occur after further arbitrary moves. The key then pays from
its actual retained credit. The earlier saved page remains unchanged. -/
theorem later {tail : List Move} (ok : run N (seed N) moves = some v)
    (funds : 0 < p.travel.key.credit) (lt : i < j) (after : run N p.travel.out tail = some u) :
    let g := retained N p.travel.out tail
    ∃ q : Pair N b u i g, 0 < q.travel.key.credit →
      run N (seed N) (((moves ++ [move (b := b) (j := j) (f := f)]) ++ tail) ++
        [move (b := b) (j := i) (f := g)]) = some q.travel.out := by
  intro g
  have keep : Retains (roofs N (j + 1) b) u g :=
    (p.restored ok).1.keep.comp (retain_run after)
  obtain ⟨q⟩ := pair_of_retained (j := i) keep (by omega)
  refine ⟨q, fun h ↦ q.replay ?_ h⟩
  rw [run_append, p.replay ok funds]
  exact after

end Pair

end TimeTravelZF.Game.Minimum
