import TimeTravelZF.OmegaGraphs

/-!
# Evaluation of finite arithmetic graphs

In any structure with Extensionality, Empty Set, Pairing and Union, form each external
numeral by iterating the von Neumann successor. On these inputs the graph formulas have
exactly the expected values. The construction does not assume that every element of an
internal least inductive set is a standard numeral.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Omega

universe u
variable {α : Type u} {R : α → α → Prop}

private theorem adjoin (pairs : ∀ a b, ∃ p, Pair R a b p)
    (unions : ∀ a, ∃ b, ∀ u, R u b ↔ ∃ v, R v a ∧ R u v) (a x : α) :
    ∃ b, ∀ u, R u b ↔ R u a ∨ u = x := by
  obtain ⟨s, hs⟩ := pairs x x
  obtain ⟨t, ht⟩ := pairs a s
  obtain ⟨b, hb⟩ := unions t
  refine ⟨b, fun u ↦ (hb u).trans ?_⟩
  constructor
  · rintro ⟨v, hv, hu⟩
    rcases (ht v).mp hv with rfl | rfl
    · exact .inl hu
    · exact .inr (((hs u).mp hu).elim id id)
  · rintro (hu | rfl)
    · exact ⟨a, (ht _).mpr (.inl rfl), hu⟩
    · exact ⟨s, (ht _).mpr (.inr rfl), (hs _).mpr (.inl rfl)⟩

/-- The common members of the two inner sets give the first coordinate. -/
theorem Ordered.common {i v p : α} (h : Ordered R i v p) (a : α) :
    (∀ t, R t p → R a t) ↔ a = i := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  constructor
  · intro ha
    exact ((hs a).mp (ha s ((hp s).mpr (.inl rfl)))).elim id id
  · rintro rfl z hz
    rcases (hp z).mp hz with rfl | rfl
    · exact (hs _).mpr (.inl rfl)
    · exact (ht _).mpr (.inl rfl)

theorem Ordered.either {i v p : α} (h : Ordered R i v p) (a : α) :
    (∃ t, R t p ∧ R a t) ↔ a = i ∨ a = v := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  constructor
  · rintro ⟨z, hz, ha⟩
    rcases (hp z).mp hz with rfl | rfl
    · exact .inl (((hs a).mp ha).elim id id)
    · exact (ht a).mp ha
  · exact fun ha ↦ ⟨t, (hp t).mpr (.inr rfl), (ht a).mpr ha⟩

/-- Pair decoding works even without extensionality, including when the coordinates agree. -/
theorem Ordered.coordinates {i j v w p : α} (h : Ordered R i v p) (k : Ordered R j w p) :
    i = j ∧ v = w := by
  have e := (k.common i).mp ((h.common i).mpr rfl)
  subst j
  have hv := (k.either v).mp ((h.either v).mpr (.inr rfl))
  have hw := (h.either w).mp ((k.either w).mpr (.inr rfl))
  exact ⟨rfl, hv.elim (fun hvi ↦ hw.elim (fun hwi ↦ hvi.trans hwi.symm) Eq.symm) id⟩

structure Numerals (R : α → α → Prop) where
  num : Nat → α
  elements : ∀ n a, R a (num n) ↔ ∃ k, k < n ∧ a = num k
  ext : ∀ a b, (∀ u, R u a ↔ R u b) → a = b
  pairing : ∀ a b, ∃ p, Pair R a b p
  union : ∀ a, ∃ b, ∀ u, R u b ↔ ∃ v, R v a ∧ R u v

namespace Numerals

open Formula

private theorem below_succ (num : Nat → α) (n : Nat) (a : α) :
    (∃ k, k < n + 1 ∧ a = num k) ↔ (∃ k, k < n ∧ a = num k) ∨ a = num n := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | rfl
    · exact .inl ⟨_, lt, rfl⟩
    · exact .inr rfl
  · rintro (⟨k, hk, he⟩ | he)
    · exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
    · exact ⟨n, Nat.lt_succ_self _, he⟩

/-- The sequence is constructed externally. Pairing and Union suffice for each successor. -/
theorem of_axioms (ρ : Nat → α)
    (he : Holds R ρ ZF.extensionality) (hz : Holds R ρ ZF.empty)
    (hp : Holds R ρ ZF.pairing) (hu : Holds R ρ ZF.union) : Nonempty (Numerals R) := by
  simp only [ZF.extensionality, ZF.empty, ZF.pairing, ZF.union, holds_all, holds_imp,
    holds_iff, holds_disj, Holds, push_zero, push_succ] at he hz hp hu
  obtain ⟨z, empty⟩ := hz
  have existsNext (a : α) : ∃ b, Successor R a b := adjoin hp hu a a
  let next := fun a ↦ Classical.choose (existsNext a)
  let num := Nat.rec (motive := fun _ ↦ α) z (fun _ a ↦ next a)
  refine ⟨⟨num, ?_, he, hp, hu⟩⟩
  intro n a
  induction n with
  | zero => simp [show num 0 = z from rfl, empty a]
  | succ n ih =>
    rw [below_succ, ← ih]
    exact Classical.choose_spec (existsNext (num n)) a

variable (M : Numerals R)

theorem zero_iff (a : α) : Zero R a ↔ a = M.num 0 := by
  have h : Zero R (M.num 0) := by
    intro u
    simp [M.elements]
  exact ⟨fun ha ↦ M.ext _ _ (fun u ↦ iff_of_false (ha u) (h u)), fun e ↦ e.symm ▸ h⟩

theorem successor_iff (n : Nat) (a : α) :
    Successor R (M.num n) a ↔ a = M.num (n + 1) := by
  have h : Successor R (M.num n) (M.num (n + 1)) := by
    intro u
    rw [M.elements, below_succ, M.elements]
  exact ⟨fun ha ↦ M.ext _ _ (fun u ↦ (ha u).trans (h u).symm), fun e ↦ e.symm ▸ h⟩

theorem mem_inductive {w : α} (hw : InductiveSet R w) (n : Nat) : R (M.num n) w := by
  induction n with
  | zero =>
    obtain ⟨a, ha, h⟩ := hw.1
    rwa [← (M.zero_iff a).mp h]
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := hw.2 _ ih
    rwa [← (M.successor_iff n a).mp h]

private theorem distinct (n : Nat) : ∀ k, k < n → M.num k ≠ M.num n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hk he
    have self : R (M.num k) (M.num n) := (M.elements n _).mpr ⟨k, hk, rfl⟩
    rw [← he] at self
    obtain ⟨j, hj, e⟩ := (M.elements k _).mp self
    exact ih k hk j hj e.symm

theorem injective {i j : Nat} (h : M.num i = M.num j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | e | gt
  · exact (M.distinct j i lt h).elim
  · exact e
  · exact (M.distinct i j gt h.symm).elim

theorem mem_iff (i j : Nat) : R (M.num i) (M.num j) ↔ i < j := by
  rw [M.elements]
  exact ⟨fun ⟨_, lt, e⟩ ↦ M.injective e ▸ lt, fun lt ↦ ⟨_, lt, rfl⟩⟩

include M in
private theorem code (i v : α) : ∃ p, Ordered R i v p := by
  obtain ⟨s, hs⟩ := M.pairing i i
  obtain ⟨t, ht⟩ := M.pairing i v
  obtain ⟨p, hp⟩ := M.pairing s t
  exact ⟨p, s, t, hs, ht, hp⟩

/-- A set of pair codes covering exactly the first `n+1` indices of a sequence. -/
private def Represents (v : Nat → α) (n : Nat) (f : α) : Prop :=
  (∀ p, R p f → ∃ k, k ≤ n ∧ Ordered R (M.num k) (v k) p) ∧
    ∀ k, k ≤ n → Entry R f (M.num k) (v k)

private theorem finite (v : Nat → α) (n : Nat) : ∃ f, M.Represents v n f := by
  induction n with
  | zero =>
    obtain ⟨p, hp⟩ := M.code (M.num 0) (v 0)
    obtain ⟨f, hf⟩ := M.pairing p p
    refine ⟨f, ?_, ?_⟩
    · intro q hq
      have e := ((hf q).mp hq).elim id id
      exact ⟨0, Nat.le_refl _, e.symm ▸ hp⟩
    · intro k hk
      have e : k = 0 := by omega
      subst k
      exact ⟨p, (hf p).mpr (.inl rfl), hp⟩
  | succ n ih =>
    obtain ⟨f, sound, total⟩ := ih
    obtain ⟨p, hp⟩ := M.code (M.num (n + 1)) (v (n + 1))
    obtain ⟨g, hg⟩ := adjoin M.pairing M.union f p
    refine ⟨g, ?_, ?_⟩
    · intro q hq
      rcases (hg q).mp hq with old | rfl
      · obtain ⟨k, hk, code⟩ := sound _ old
        exact ⟨k, Nat.le_succ_of_le hk, code⟩
      · exact ⟨_, Nat.le_refl _, hp⟩
    · intro k hk
      rcases Nat.lt_or_eq_of_le hk with old | rfl
      · obtain ⟨q, hq, code⟩ := total k (Nat.le_of_lt_succ old)
        exact ⟨q, (hg q).mpr (.inl hq), code⟩
      · exact ⟨p, (hg p).mpr (.inr rfl), hp⟩

private theorem read {v : Nat → α} {n k : Nat} {f a : α}
    (h : M.Represents v n f) (entry : Entry R f (M.num k) a) : a = v k := by
  obtain ⟨p, hp, code⟩ := entry
  obtain ⟨j, _, other⟩ := h.1 p hp
  obtain ⟨idx, value⟩ := code.coordinates other
  exact value.trans (congrArg v (M.injective idx).symm)

private theorem graph {v : Nat → α} {n : Nat} {f : α} (h : M.Represents v n f) :
    Graph R f (M.num n) := by
  constructor
  · intro p hp
    obtain ⟨k, hk, code⟩ := h.1 p hp
    refine ⟨M.num k, v k, ?_, code⟩
    rcases Nat.lt_or_eq_of_le hk with lt | rfl
    · exact .inl ((M.mem_iff k n).mpr lt)
    · exact .inr rfl
  · intro i hi
    obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ i = M.num k := by
      rcases hi with lt | rfl
      · obtain ⟨k, hk, e⟩ := (M.elements n i).mp lt
        exact ⟨k, Nat.le_of_lt hk, e⟩
      · exact ⟨n, Nat.le_refl _, rfl⟩
    exact ⟨v k, h.2 k hk, fun _ e ↦ M.read h e⟩

/-- A prescribed sequence suffices. The step only needs to be deterministic at values
on that sequence. No function space or infinite graph is required inside the structure. -/
theorem trace_iff (v : Nat → α) (start : α → Prop) (step : α → α → Prop)
    (base : ∀ a, start a ↔ a = v 0)
    (next : ∀ k a, step (v k) a ↔ a = v (k + 1)) (n : Nat) (z : α) :
    Trace R (M.num n) z start step ↔ z = v n := by
  constructor
  · rintro ⟨f, hf, ⟨i, a, hi, ha, hb⟩, last, hs⟩
    have values (k : Nat) (hk : k ≤ n) : Entry R f (M.num k) (v k) := by
      induction k with
      | zero => rwa [← (M.zero_iff i).mp hi, ← (base a).mp hb]
      | succ k ih =>
        have prev := ih (by omega)
        obtain ⟨j, u, hj, hu, stepOk⟩ := hs _ _ ((M.mem_iff k n).mpr hk) prev
        rwa [← (M.successor_iff k j).mp hj, ← (next k u).mp stepOk]
    obtain ⟨b, _, unique⟩ := hf.2 (M.num n) (.inr rfl)
    exact (unique z last).trans (unique _ (values n (Nat.le_refl _))).symm
  · rintro rfl
    obtain ⟨f, h⟩ := M.finite v n
    refine ⟨f, M.graph h, ⟨_, _, (M.zero_iff _).mpr rfl, h.2 0 (Nat.zero_le _),
      (base _).mpr rfl⟩, h.2 n (Nat.le_refl _), ?_⟩
    intro i a hi ha
    obtain ⟨k, hk, rfl⟩ := (M.elements n i).mp hi
    rw [M.read h ha]
    exact ⟨_, _, (M.successor_iff k _).mpr rfl, h.2 (k + 1) hk, (next k _).mpr rfl⟩

theorem add_iff (m n : Nat) (z : α) : Add R (M.num m) (M.num n) z ↔ z = M.num (m + n) :=
  M.trace_iff (fun k ↦ M.num (m + k)) _ _ (fun _ ↦ Iff.rfl)
    (fun k ↦ M.successor_iff (m + k)) n z

theorem mul_iff (m n : Nat) (z : α) : Mul R (M.num m) (M.num n) z ↔ z = M.num (m * n) := by
  have step (k a) : Add R (M.num (m * k)) (M.num m) a ↔ a = M.num (m * (k + 1)) := by
    rw [Nat.mul_succ, M.add_iff]
  exact M.trace_iff (fun k ↦ M.num (m * k)) _ _ M.zero_iff step n z

end Numerals
end TimeTravelZF.ZF.Omega
