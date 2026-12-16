import TimeTravelZF.Regularity

/-! Maps of §3 on the executable game. Only valid slots are used in
the two graph tests. Credit is a lower bound on the actual copy. -/
set_option autoImplicit false

namespace TimeTravelZF.Game
open GraphFacts

variable {a b c : Board} {f g : Nat → Nat} {r q i j : Nat}

structure Graded (a b : Board) (f : Nat → Nat) (r : Nat) : Prop where
  copy : Copy a.dots b.dots f
  funds : ∀ {i d e}, a.dots[i]? = some d → b.dots[f i]? = some e →
    min d.credit r ≤ e.credit
  same : ∀ {i j}, i < a.dots.length → j < a.dots.length →
    a.same i j = true → b.same (f i) (f j) = true
  below : ∀ {i j}, i < a.dots.length → j < a.dots.length →
    a.below i j = true → b.below (f i) (f j) = true

namespace Graded

theorem valid (h : Graded a b f r) (hi : i < a.dots.length) : f i < b.dots.length := by
  obtain ⟨_,e,_⟩ := h.copy.lookup (List.getElem?_eq_getElem hi)
  exact (List.getElem?_eq_some_iff.mp e).choose

theorem weaken (h : Graded a b f r) (le : q ≤ r) : Graded a b f q := by
  refine ⟨h.copy, ?_, h.same, h.below⟩
  intro i d e hd he
  have := h.funds hd he
  omega

theorem refl (a : Board) (r : Nat) : Graded a a id r := by
  refine ⟨(Retains.refl ⟨[],a⟩).dots, ?_, fun _ _ h => h, fun _ _ h => h⟩
  intro i d e hd he
  cases Option.some.inj (hd.symm.trans he)
  exact Nat.min_le_left _ _

theorem comp (h : Graded a b f r) (k : Graded b c g q) :
    Graded a c (g ∘ f) (min r q) := by
  refine ⟨h.copy.comp k.copy, ?_, fun hi hj e => k.same (h.valid hi) (h.valid hj)
    (h.same hi hj e), fun hi hj e => k.below (h.valid hi) (h.valid hj) (h.below hi hj e)⟩
  intro i d u hd hu
  obtain ⟨e, he, _⟩ := h.copy.lookup hd
  have := h.funds hd he
  have bound := k.funds he hu
  omega

theorem chain (h : Graded a b f r) (k : Graded b c g r) :
    Graded a c (g ∘ f) r := by simpa only [Nat.min_self] using h.comp k

theorem of_preserves (h : Regularity.Preserves a b) (r : Nat) : Graded a b id r := by
  refine ⟨⟨fun e => e, fun {i d} hd => ⟨d,h.lookup hd,rfl,rfl,by simp⟩⟩, ?_, h.same, h.below⟩
  intro i d e hd he
  cases Option.some.inj ((h.lookup hd).symm.trans he)
  exact Nat.min_le_left _ _

variable {s u : State} {N x z y t k : Nat}

theorem of_draw (ok : draw N s x k = some u) (r : Nat) : Graded s.now u.now id r :=
  of_preserves (Regularity.preserves_draw ok) r

theorem restored (d : Travel s N x z y t j) (recS : s.Recorded) (r : Nat) :
    Graded d.past d.out.now id r := by
  refine ⟨d.copies.1, ?_, fun _ _ => d.past_same recS, d.past_below⟩
  intro i p e hp he
  cases Option.some.inj ((d.past_lookup hp).symm.trans he)
  exact Nat.min_le_left _ _

theorem carried (d : Travel s N x z y t j) (recS : s.Recorded) (sat : s.now.Saturated) :
    Graded s.now d.out.now d.shift (d.key.credit - 1) := by
  refine ⟨d.copies.2, ?_, fun _ _ => d.future_same recS, fun _ _ => d.future_below sat⟩
  intro i p e hp he
  cases Option.some.inj ((d.future_lookup hp).symm.trans he)
  exact Nat.le_refl _

theorem companion_map (h : Graded a b f r) {d e d' e' : Dot}
    (hd : a.dots[i]? = some d) (he : a.dots[j]? = some e)
    (hd' : b.dots[f i]? = some d') (he' : b.dots[f j]? = some e')
    (pair : companion i d e = true) : companion (f i) d' e' = true := by
  obtain ⟨_,hu,_,_,hist⟩ := h.copy.lookup hd
  obtain ⟨_,hv,_,roof,other⟩ := h.copy.lookup he
  cases Option.some.inj (hu.symm.trans hd')
  cases Option.some.inj (hv.symm.trans he')
  obtain ⟨hr,all⟩ := (companion_iff ..).mp pair
  apply (companion_iff ..).mpr
  refine ⟨roof.trans hr, ?_⟩
  intro v
  rw [hist, other, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases (all w).mp hw with hw | rfl
    · exact .inl ⟨w,hw,rfl⟩
    · exact .inr rfl
  · rintro (⟨w,hw,rfl⟩ | rfl)
    · exact ⟨w,(all w).mpr (.inl hw),rfl⟩
    · exact ⟨i,(all i).mpr (.inr rfl),rfl⟩

end Graded
end TimeTravelZF.Game
