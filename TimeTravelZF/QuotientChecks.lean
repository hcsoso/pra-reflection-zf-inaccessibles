import TimeTravelZF.LocalCoding

/-! Sanity checks on the fixed binary formulas in arbitrary raw structures
with the four stated bounds. These are external correctness lemmas. -/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Bisimulation
open Formula

universe u
variable {α : Type u} {R : α → α → Prop} (H : Bounds R)

include H

private theorem localize (P : α → α → Prop) (A : Formula) (ρ : Nat → α)
    (spec : ∀ a b, Holds R (push a (push b ρ)) A ↔ P a b)
    (bis : Matches R P) {x y : α} (h : P x y) : Same R x y := by
  refine same_of_matches H ?_ bis h
  intro V
  obtain ⟨f, hf⟩ := encode H V A ρ
  exact ⟨f, fun a b => by rw [hf, spec]⟩

variable {x y z x' y' : α}

theorem same_symm (h : Same R x y) : Same R y x := by
  refine localize H (fun a b => Same R b a) (templates.translate (.eq 1 0))
    (fun _ => x) (fun _ _ => holds_equality R _ 1 0) ?_ h
  intro a b hab
  obtain ⟨forth, back⟩ := same_matches R b a hab
  exact ⟨back, forth⟩

theorem same_trans (h : Same R x y) (k : Same R y z) : Same R x z := by
  refine localize H (fun a b => ∃ c, Same R a c ∧ Same R c b)
    (.ex (.conj (templates.translate (.eq 1 0)) (templates.translate (.eq 0 2))))
    (fun _ => x) ?_ ?_ ⟨y, h, k⟩
  · intro a b
    simp only [Holds, holds_equality, push_zero, push_succ]
  · rintro a b ⟨c, ac, cb⟩
    obtain ⟨af, ab⟩ := same_matches R a c ac
    obtain ⟨cf, cc⟩ := same_matches R c b cb
    constructor
    · intro u hu
      obtain ⟨w, hw, uw⟩ := af u hu
      obtain ⟨v, hv, wv⟩ := cf w hw
      exact ⟨v, hv, w, uw, wv⟩
    · intro v hv
      obtain ⟨w, hw, wv⟩ := cc v hv
      obtain ⟨u, hu, uw⟩ := ab w hw
      exact ⟨u, hu, w, uw, wv⟩

theorem same_congr (hx : Same R x x') (hy : Same R y y') :
    Same R x y ↔ Same R x' y' :=
  ⟨fun h => same_trans H (same_symm H hx) (same_trans H h hy),
    fun h => same_trans H hx (same_trans H h (same_symm H hy))⟩

theorem belongs_congr (hx : Same R x x') (hy : Same R y y') :
    Belongs R x y ↔ Belongs R x' y' := by
  obtain ⟨forth, back⟩ := same_matches R y y' hy
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, ab⟩ := forth a ha
    exact ⟨b, hb, (same_congr H hx ab).mp h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, ab⟩ := back b hb
    exact ⟨a, ha, (same_congr H hx ab).mpr h⟩

theorem ext (e : ∀ a, Belongs R a x ↔ Belongs R a y) : Same R x y := by
  refine localize H (fun a b => Same R a b ∨ a = x ∧ b = y)
    ((templates.translate (.eq 0 1)).disj (.conj (.eq 0 2) (.eq 1 3)))
    (push x (fun _ => y)) ?_ ?_ (Or.inr ⟨rfl, rfl⟩)
  · intro a b
    simp only [holds_disj, holds_equality, Holds, push_zero, push_succ]
  · intro a b h
    rcases h with hab | ⟨rfl, rfl⟩
    · obtain ⟨forth, back⟩ := same_matches R a b hab
      constructor
      · intro u hu
        obtain ⟨v, hv, huv⟩ := forth u hu
        exact ⟨v, hv, Or.inl huv⟩
      · intro v hv
        obtain ⟨u, hu, huv⟩ := back v hv
        exact ⟨u, hu, Or.inl huv⟩
    · constructor
      · intro u hu
        obtain ⟨v, hv, huv⟩ := (e u).mp ⟨u, hu, same_refl H u⟩
        exact ⟨v, hv, Or.inl huv⟩
      · intro v hv
        obtain ⟨u, hu, hvu⟩ := (e v).mpr ⟨v, hv, same_refl H v⟩
        exact ⟨u, hu, Or.inl (same_symm H hvu)⟩

end TimeTravelZF.ZF.Bisimulation
