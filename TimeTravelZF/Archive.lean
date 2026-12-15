import TimeTravelZF.Game
import TimeTravelZF.GraphFacts

/-!
# Birth pages of a replay

Every occurrence remembers an injection from its original page. Copying a board
composes this injection with the inclusion of the copy, even on a trip that identifies
points. We use the common archive to prove that such identifications preserve ticks.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game

open Dots (Graph Edges)
open GraphFacts

variable {a b c : List Dot} {f g : Nat → Nat} {i j k : Nat} {d e : Dot}

/-- The part of an injection on individuals needed to transport histories.
Only the action of the function on valid source slots is used. -/
structure Copy (a b : List Dot) (f : Nat → Nat) : Prop where
  inj : ∀ {i j}, f i = f j → i = j
  lookup : ∀ {i d}, a[i]? = some d → ∃ e, b[f i]? = some e ∧ e.tick = d.tick ∧
    e.roof = d.roof ∧ e.hist = d.hist.map f

theorem Copy.comp (first : Copy a b f) (last : Copy b c g) : Copy a c (g ∘ f) := by
  refine ⟨fun eq ↦ first.inj (last.inj eq), ?_⟩
  intro i d hd
  obtain ⟨e, he, te, re, ie⟩ := first.lookup hd
  obtain ⟨v, hv, tv, rv, iv⟩ := last.lookup he
  exact ⟨v, hv, tv.trans te, rv.trans re, by rw [iv, ie, List.map_map]⟩

private theorem old_lookup {α : Type} {l : List α} {u : α} (h : l[i]? = some u)
    (r : List α) : (l ++ r)[i]? = some u := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]

theorem Copy.left (a b : List Dot) : Copy a (a ++ b) id :=
  ⟨fun h ↦ h, fun {i d} h ↦ ⟨d, old_lookup h b, rfl, rfl, by simp⟩⟩

theorem Copy.right (a b : List Dot) (cap : Nat) :
    Copy b (a ++ b.map (Dot.carry a.length cap)) (a.length + ·) := by
  refine ⟨fun h ↦ Nat.add_left_cancel h, ?_⟩
  intro i d h
  refine ⟨d.carry a.length cap, ?_, rfl, rfl, rfl⟩
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, h]
  rfl

/-- A history lists the image of its birth page in the original slot order. -/
def PageImage (a b : List Dot) (hist : List Nat) : Prop :=
  ∃ f, Copy a b f ∧ hist = (List.range a.length).map f

variable {L : List Nat}

theorem PageImage.transport (h : PageImage a b L) (copy : Copy b c g) :
    PageImage a c (L.map g) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨_, hf.comp copy, List.map_map⟩

theorem PageImage.coord (h : PageImage a b L) (hi : L[i]? = some j) :
    ∃ d e, a[i]? = some d ∧ b[j]? = some e ∧ e.tick = d.tick := by
  obtain ⟨f, hf, rfl⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [List.length_map, List.length_range] at lt
  rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.some.injEq] at hi
  subst j
  obtain ⟨v, hv, tv, _⟩ := hf.lookup (List.getElem?_eq_getElem lt)
  exact ⟨_, v, List.getElem?_eq_getElem lt, hv, tv⟩

/-- The recorded list of ticks depends only on the page, including when ticks repeat. -/
def tickAt (a : List Dot) (i : Nat) : Nat := (a[i]?.map Dot.tick).getD 0

theorem tickAt_eq (h : a[i]? = some d) : tickAt a i = d.tick := by simp [tickAt, h]

theorem PageImage.ticks (h : PageImage a b L) :
    L.map (tickAt b) = a.map Dot.tick := by
  obtain ⟨f, hf, rfl⟩ := h
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.length_map] at hj
  obtain ⟨v, hv, tv, _⟩ := hf.lookup (List.getElem?_eq_getElem hj)
  simpa using (tickAt_eq hv).trans tv

/-- Both endpoints of an identification exist and have the same tick. -/
def SameTick (a : List Dot) (i j : Nat) : Prop :=
  ∃ d e, a[i]? = some d ∧ a[j]? = some e ∧ d.tick = e.tick

theorem SameTick.copy (h : SameTick a i j) (copy : Copy a b f) :
    SameTick b (f i) (f j) := by
  obtain ⟨d, e, hd, he, eq⟩ := h
  obtain ⟨v, hv, tv, _⟩ := copy.lookup hd
  obtain ⟨w, hw, tw, _⟩ := copy.lookup he
  exact ⟨v, w, hv, hw, tv.trans (eq.trans tw.symm)⟩

theorem SameTick.labels (h : SameTick a i j) : tickAt a i = tickAt a j := by
  obtain ⟨d, e, hd, he, eq⟩ := h
  rw [tickAt_eq hd, tickAt_eq he, eq]

private theorem saturated {glue down : Edges} {n : Nat} (len : a.length = n)
    (valid : ∀ {i j}, (i, j) ∈ glue → SameTick a i j)
    (edge : (i, j) ∈ (Graph.saturate n glue down).same) : SameTick a i j := by
  obtain ⟨hi, hj⟩ := same_bounds edge
  rw [← len] at hi hj
  have hd := List.getElem?_eq_getElem hi
  have he := List.getElem?_eq_getElem hj
  refine ⟨_, _, hd, he, ?_⟩
  rw [← tickAt_eq hd, ← tickAt_eq he]
  exact same_labels _ (fun h ↦ (valid h).labels) edge

/-- A board and its point equalities agree with the archive. -/
structure Board.Recorded (board : Board) (pages : List Board) : Prop where
  history : ∀ {d}, d ∈ board.dots → ∃ p, pages[d.tick]? = some p ∧
    PageImage p.dots board.dots d.hist
  same : ∀ {i j}, (i, j) ∈ board.graph.same → SameTick board.dots i j

/-- The invariant includes saved boards because either side of a trip can supply dots. -/
structure State.Recorded (s : State) : Prop where
  now : s.now.Recorded s.archive
  saved : ∀ {p}, p ∈ s.archive → p.Recorded s.archive

variable {s u : State} {pages : List Board} {p q : Board} {N x z y t : Nat}

theorem Board.Recorded.image (h : q.Recorded pages) (hd : d ∈ q.dots)
    (hp : pages[d.tick]? = some p) : PageImage p.dots q.dots d.hist := by
  obtain ⟨r, hr, image⟩ := h.history hd
  cases Option.some.inj (hr.symm.trans hp)
  exact image

theorem Board.Recorded.tick_same (h : q.Recorded pages) (hi : q.dots[i]? = some d)
    (hj : q.dots[j]? = some e) (eq : q.same i j = true) : d.tick = e.tick := by
  rw [← tickAt_eq hi, ← tickAt_eq hj]
  exact (h.same (List.contains_iff_mem.mp eq)).labels

private theorem Board.Recorded.extend (h : q.Recorded pages) (p : Board) :
    q.Recorded (pages ++ [p]) := by
  refine ⟨?_, h.same⟩
  intro d hd
  obtain ⟨r, hr, image⟩ := h.history hd
  exact ⟨r, old_lookup hr _, image⟩

theorem State.Recorded.birth (h : s.Recorded) (N : Nat) (base : Option Nat) :
    (s.birth N base).Recorded := by
  let dot : Dot := ⟨base.isNone, s.archive.length, N, List.range s.now.dots.length⟩
  have left := Copy.left s.now.dots [dot]
  constructor
  · constructor
    · intro d hd
      change d ∈ s.now.dots ++ [dot] at hd
      rcases List.mem_append.mp hd with old | fresh
      · obtain ⟨r, hr, image⟩ := h.now.history old
        have copied := image.transport left
        rw [List.map_id] at copied
        exact ⟨r, old_lookup hr _, copied⟩
      · obtain rfl := List.mem_singleton.mp fresh
        refine ⟨s.now, ?_, id, left, (List.map_id _).symm⟩
        change (s.archive ++ [s.now])[s.archive.length]? = some s.now
        simp
    · intro i j eq
      exact saturated (a := s.now.dots ++ [dot]) (by simp)
        (fun e ↦ (h.now.same e).copy left) eq
  · intro r hr
    change r ∈ s.archive ++ [s.now] at hr
    rcases List.mem_append.mp hr with old | fresh
    · exact (h.saved old).extend _
    · obtain rfl := List.mem_singleton.mp fresh
      exact h.now.extend _

private theorem across (left : Copy a c id) (right : Copy b c f) (hd : a[i]? = some d)
    (he : b[j]? = some e) (eq : d.tick = e.tick) : SameTick c i (f j) := by
  obtain ⟨v, hv, tv, _⟩ := left.lookup hd
  obtain ⟨w, hw, tw, _⟩ := right.lookup he
  exact ⟨v, w, hv, hw, tv.trans (eq.trans tw.symm)⟩

variable {key mark pivot : Dot} {image : Nat}

/-- In (6) the pivot and key refer to one archive entry. Point equality alone
does not equate the slots in their histories. -/
theorem Board.Recorded.common_page (live : q.Recorded pages) (past : p.Recorded pages)
    (keyAt : q.dots[x]? = some key) (markIn : mark ∈ q.dots)
    (page : pages[mark.tick]? = some p) (pivotAt : p.dots[j]? = some pivot)
    (coord : mark.hist[j]? = some image) (hit : q.same image x = true) :
    pivot.tick = key.tick ∧ ∃ r, pages[pivot.tick]? = some r ∧
      PageImage r.dots p.dots pivot.hist ∧ PageImage r.dots q.dots key.hist := by
  obtain ⟨v, w, hv, hw, tw⟩ := (live.image markIn page).coord coord
  cases Option.some.inj (hv.symm.trans pivotAt)
  have eq := tw.symm.trans (live.tick_same hw keyAt hit)
  obtain ⟨r, hr, hp⟩ := past.history (List.mem_of_getElem? hv)
  exact ⟨eq, r, hr, hp, live.image (List.mem_of_getElem? keyAt) (eq ▸ hr)⟩

/-- Both identifications and their saturation preserve ticks. The lower-set
argument works for every subset of the restored board. -/
theorem Board.Recorded.paste (live : q.Recorded pages) (past : p.Recorded pages)
    (keyAt : q.dots[x]? = some key) (markIn : mark ∈ q.dots)
    (page : pages[mark.tick]? = some p) (pivotAt : p.dots[j]? = some pivot)
    (coord : mark.hist[j]? = some image) (hit : q.same image x = true) (z : Nat) :
    (Game.paste p q key mark pivot j z).Recorded pages := by
  let m := p.dots.length
  let cap := key.credit - 1
  let future := q.dots.map (Dot.carry m cap)
  have left := Copy.left p.dots future
  have right := Copy.right p.dots q.dots cap
  constructor
  · intro d hd
    change d ∈ p.dots ++ future at hd
    rcases List.mem_append.mp hd with old | new
    · obtain ⟨r, hr, h⟩ := past.history old
      have copied := h.transport left
      rw [List.map_id] at copied
      exact ⟨r, hr, copied⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp new
      obtain ⟨r, hr, h⟩ := live.history hv
      exact ⟨r, hr, h.transport right⟩
  · intro i k edge
    refine saturated (a := p.dots ++ future) (n := m + q.dots.length)
      (by simp [future, m]) ?_ edge
    intro u v h
    simp only [List.mem_append] at h
    rcases h with ((old | new) | hist) | lower
    · exact (past.same old).copy left
    · obtain ⟨⟨i, k⟩, eq, pair⟩ := List.mem_map.mp new
      cases pair
      exact (live.same eq).copy right
    · obtain ⟨_, r, _, hp, hk⟩ := live.common_page past keyAt markIn page pivotAt coord hit
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hist
      obtain ⟨hl₁, hl₂⟩ := List.getElem?_zip_eq_some.mp hl
      rw [List.getElem?_map, Option.map_eq_some_iff] at hl₂
      obtain ⟨w, hw, shift⟩ := hl₂
      change m + w = v at shift
      subst v
      obtain ⟨d, a, hd, ha, ta⟩ := hp.coord hl₁
      obtain ⟨e, b, he, hb, tb⟩ := hk.coord hw
      cases Option.some.inj (hd.symm.trans he)
      exact across left right ha hb (ta.trans tb.symm)
    · obtain ⟨⟨i, w⟩, hw, pair⟩ := List.mem_map.mp lower
      cases pair
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp hw).1
      obtain ⟨hl₁, hl₂⟩ := List.getElem?_zip_eq_some.mp hl
      obtain ⟨d, e, hd, he, eq⟩ := (live.image markIn page).coord hl₂
      have lt := (List.getElem?_eq_some_iff.mp hd).choose
      have li : l = i := Option.some.inj ((List.getElem?_range lt).symm.trans hl₁)
      subst i
      exact across left right hd he eq.symm

theorem recorded_seed (N : Nat) : (seed N).Recorded := by
  let empty : State := ⟨[], ⟨[], ⟨[], []⟩, N, none⟩⟩
  have h : empty.Recorded := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [empty]
  exact (h.birth N none).birth N none

theorem State.Recorded.inserts (h : s.Recorded) (N k x : Nat) :
    (Game.inserts N k x s).Recorded := by
  induction k generalizing s x with
  | zero => exact h
  | succ _ ih => exact ih (h.birth N (some x)) _

theorem State.Recorded.roofs (h : s.Recorded) (N k : Nat) :
    (Game.roofs N k s).Recorded := by
  induction k generalizing s with
  | zero => exact h
  | succ _ ih => exact ih (h.birth N none)

private theorem checked {P : Prop} [Decidable P] {v : Unit}
    (h : (guard P : Option Unit) = some v) : P := by
  by_cases hp : P
  · exact hp
  · simp [guard, hp] at h

theorem State.Recorded.draw (h : s.Recorded) (ok : Game.draw N s x k = some u) :
    u.Recorded := by
  simp only [Game.draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, _, _, rfl⟩ := ok
  apply State.Recorded.roofs
  apply State.Recorded.inserts
  exact ⟨⟨h.now.history, h.now.same⟩, h.saved⟩

theorem State.Recorded.trip (h : s.Recorded) (ok : Game.trip N s x z y t j = some u) :
    u.Recorded := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [tripBoard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨key, keyAt, _, _, _, _, mark, markAt, _, _, p, page, pivot, pivotAt,
    image, coord, _, guardLast, rfl⟩ := hb
  have past := h.saved (List.mem_of_getElem? page)
  exact ⟨h.now.paste past keyAt (List.mem_of_getElem? markAt) page pivotAt coord
    (checked guardLast).2.2 z, h.saved⟩

theorem State.Recorded.run {moves : List Move} (h : s.Recorded)
    (ok : Game.run N s moves = some u) : u.Recorded := by
  induction moves generalizing s with
  | nil =>
    cases ok
    exact h
  | cons move moves ih =>
    obtain ⟨v, stepOk, rest⟩ := Option.bind_eq_some_iff.mp ok
    refine ih ?_ rest
    cases move with
    | draw _ _ => exact h.draw stepOk
    | trip _ _ _ _ _ => exact h.trip stepOk

/-- Every successful replay from the two seeds has consistent histories and
tick-preserving point equality on every saved page and on the current board. -/
theorem recorded_run {moves : List Move} (ok : run N (seed N) moves = some u) :
    u.Recorded := (recorded_seed N).run ok

end TimeTravelZF.Game
