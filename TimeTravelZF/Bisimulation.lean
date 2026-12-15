import TimeTravelZF.ObjectTranslation
import TimeTravelZF.OmegaEvaluation

/-! Fixed pure formulas for the quotient interpretation. Every relation
entry is read in left-to-right order, even when the right member is given
first. No uniqueness of raw pair representatives is required. -/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Bisimulation
open Formula ObjectTranslation

universe u

def forth (f x y : Nat) : Formula :=
  all ((mem 0 (x+1)).imp (ex (.conj (mem 0 (y+2)) (Omega.entry (f+2) 1 0))))

def back (f x y : Nat) : Formula :=
  all ((mem 0 (y+1)).imp (ex (.conj (mem 0 (x+2)) (Omega.entry (f+2) 0 1))))

def bisim (f : Nat) : Formula :=
  all (all ((Omega.entry (f+2) 1 0).imp
    (.conj (forth (f+2) 1 0) (back (f+2) 1 0))))

def same : Formula := ex (.conj (bisim 0) (Omega.entry 0 1 2))

def belongs : Formula := ex (.conj (mem 0 2) (atom same 1 0))

theorem same_scoped : same.Scoped 2 := by decide

theorem belongs_scoped : belongs.Scoped 2 := by
  rw [belongs, scoped_ex, scoped_conj]
  exact ⟨by decide, scoped_atom same_scoped (by decide) (by decide)⟩

def templates : ObjectTranslation := ⟨same, belongs, same_scoped, belongs_scoped⟩

variable {α : Type u} (R : α → α → Prop)

def Matches (P : α → α → Prop) : Prop :=
  ∀ x y, P x y →
    (∀ u, R u x → ∃ v, R v y ∧ P u v) ∧ (∀ v, R v y → ∃ u, R u x ∧ P u v)

def Same (x y : α) := ∃ f, Matches R (Omega.Entry R f) ∧ Omega.Entry R f x y

def Belongs (x y : α) := ∃ z, R z y ∧ Same R x z

theorem holds_bisim (ρ : Nat → α) (f : Nat) :
    Holds R ρ (bisim f) ↔ Matches R (Omega.Entry R (ρ f)) := by
  simp only [bisim, forth, back, holds_all, holds_imp, Holds, Omega.holds_entry,
    push_zero, push_succ, Matches]

theorem holds_same (ρ : Nat → α) :
    Holds R ρ same ↔ Same R (ρ 0) (ρ 1) := by
  simp only [same, Holds, holds_bisim, Omega.holds_entry, push_zero, push_succ, Same]

theorem holds_equality (ρ : Nat → α) (i j : Nat) :
    Holds R ρ (templates.translate (.eq i j)) ↔ Same R (ρ i) (ρ j) := by
  change Holds R ρ (atom same i j) ↔ _
  rw [atom, holds_rename, holds_same]
  rfl

theorem holds_belongs (ρ : Nat → α) :
    Holds R ρ belongs ↔ Belongs R (ρ 0) (ρ 1) := by
  simp only [belongs, Holds, atom, holds_rename, holds_same, Function.comp_apply,
    push_zero, push_succ, Belongs]

theorem holds_membership (ρ : Nat → α) (i j : Nat) :
    Holds R ρ (templates.translate (.mem i j)) ↔ Belongs R (ρ i) (ρ j) := by
  change Holds R ρ (atom belongs i j) ↔ _
  rw [atom, holds_rename, holds_belongs]
  rfl

/-- The original relation code also certifies the equality of each reply. -/
theorem same_matches : Matches R (Same R) := by
  rintro x y ⟨f, hf, hxy⟩
  obtain ⟨left, right⟩ := hf x y hxy
  constructor
  · intro u hu
    obtain ⟨v, hv, huv⟩ := left u hu
    exact ⟨v, hv, f, hf, huv⟩
  · intro v hv
    obtain ⟨u, hu, huv⟩ := right v hv
    exact ⟨u, hu, f, hf, huv⟩

end TimeTravelZF.ZF.Bisimulation
