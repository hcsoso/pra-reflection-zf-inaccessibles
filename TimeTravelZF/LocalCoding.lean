import TimeTravelZF.Bisimulation

/-! Restrict a pure binary formula to a transitive bound. Two covers
bound the codes. The separating formula may mention parameters outside
both covers. The lemmas check the construction for any raw relation
satisfying the indicated object principles. -/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Bisimulation
open Formula

universe u

private def shiftParams := push 0 (push 1 (fun k => k+4))

/-- Starting in [p,V,parameters], quantify y then x so that the source
matrix sees [x,y,parameters] after simultaneous renaming. -/
def selectPair (A : Formula) :=
  ex (ex (.conj (mem 0 3) (.conj (mem 1 3)
    (.conj (Omega.ordered 0 1 2) (A.rename shiftParams)))))

theorem scoped_selectPair {n : Nat} {A : Formula} (h : A.Scoped (n+2)) :
    (selectPair A).Scoped (n+2) := by
  have hp : (Omega.ordered 0 1 2).Scoped 4 := by decide
  simp only [selectPair, scoped_ex, scoped_conj, scoped_mem]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, scoped_mono hp (by omega), ?_⟩
  apply scoped_rename h
  intro k hk
  match k with
  | 0 => exact Nat.succ_pos _
  | 1 => change 1 < _; omega
  | k+2 => change k + 4 < _; omega

variable {α : Type u} {R : α → α → Prop}

theorem holds_selectPair (A : Formula) (ρ : Nat → α) (p V : α) :
    Holds R (push p (push V ρ)) (selectPair A) ↔
      ∃ y x, R x V ∧ R y V ∧ Omega.Ordered R x y p ∧ Holds R (push x (push y ρ)) A := by
  have h (x y : α) :
      push x (push y (push p (push V ρ))) ∘ shiftParams = push x (push y ρ) := by
    funext k
    match k with | 0 | 1 | _ + 2 => rfl
  simp only [selectPair, Holds, Omega.holds_ordered, holds_rename, h, push_zero, push_succ]

/-- Only pure formulas can be used in the last field. -/
structure Bounds (R : α → α → Prop) : Prop where
  pair : ∀ x y, ∃ p, Omega.Pair R x y p
  cover : ∀ V, ∃ C, ∀ q, (∀ z, R z q → R z V) → ∃ p, R p C ∧ ∀ z, R z p ↔ R z q
  roof : ∀ x y, ∃ V, R x V ∧ R y V ∧ ∀ a b, R a V → R b a → R b V
  separate : ∀ V (B : Formula) (ρ : Nat → α),
    ∃ s, ∀ p, R p s ↔ R p V ∧ Holds R (push p ρ) B

variable (H : Bounds R)
include H

private theorem pairBound (V : α) :
    ∃ C, ∀ x y, R x V → R y V → ∃ p, R p C ∧ Omega.Pair R x y p := by
  obtain ⟨C, copy⟩ := H.cover V
  refine ⟨C, fun x y hx hy => ?_⟩
  obtain ⟨q, hq⟩ := H.pair x y
  have sub (z : α) (hz : R z q) : R z V := by
    rcases (hq z).mp hz with rfl | rfl <;> assumption
  obtain ⟨p, hp, sameMembers⟩ := copy q sub
  exact ⟨p, hp, fun z => (sameMembers z).trans (hq z)⟩

theorem encode (V : α) (A : Formula) (ρ : Nat → α) :
    ∃ f, ∀ x y, Omega.Entry R f x y ↔
      R x V ∧ R y V ∧ Holds R (push x (push y ρ)) A := by
  obtain ⟨C, inner⟩ := pairBound H V
  obtain ⟨D, outer⟩ := pairBound H C
  obtain ⟨f, hf⟩ := H.separate D (selectPair A) (push V ρ)
  simp only [holds_selectPair] at hf
  refine ⟨f, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, code⟩
    obtain ⟨_, b, a, ha, hb, other, test⟩ := (hf p).mp hp
    obtain ⟨rfl, rfl⟩ := code.coordinates other
    exact ⟨ha, hb, test⟩
  · rintro ⟨hx, hy, test⟩
    obtain ⟨s, hs, single⟩ := inner x x hx hx
    obtain ⟨t, ht, both⟩ := inner x y hx hy
    obtain ⟨p, hp, out⟩ := outer s t hs ht
    have code : Omega.Ordered R x y p := ⟨s, t, single, both, out⟩
    exact ⟨p, (hf p).mpr ⟨hp, y, x, hx, hy, code, test⟩, code⟩

theorem same_of_matches {P : α → α → Prop} {x y : α}
    (coded : ∀ V, ∃ f, ∀ a b, Omega.Entry R f a b ↔ R a V ∧ R b V ∧ P a b)
    (bis : Matches R P) (h : P x y) : Same R x y := by
  obtain ⟨V, hx, hy, closed⟩ := H.roof x y
  obtain ⟨f, hf⟩ := coded V
  refine ⟨f, ?_, (hf x y).mpr ⟨hx, hy, h⟩⟩
  intro a b hab
  obtain ⟨ha, hb, rel⟩ := (hf a b).mp hab
  obtain ⟨forth, back⟩ := bis a b rel
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := forth u hu
    exact ⟨v, hv, (hf u v).mpr ⟨closed a u ha hu, closed b v hb hv, huv⟩⟩
  · intro v hv
    obtain ⟨u, hu, huv⟩ := back v hv
    exact ⟨u, hu, (hf u v).mpr ⟨closed a u ha hu, closed b v hb hv, huv⟩⟩

theorem same_refl (x : α) : Same R x x := by
  apply same_of_matches H (P := Eq) _ _ (rfl : x = x)
  · exact fun V => encode H V (.eq 0 1) (fun _ => x)
  · rintro a _ rfl
    exact ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩

end TimeTravelZF.ZF.Bisimulation
