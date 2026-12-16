import TimeTravelZF.AuxRules

/-! A structural rule selects evidence by formula. Repeated requests
use the same first matching slot. Distinct evidence for two copies of
a source formula is allowed. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux

def slot (A : F) : Ctx → Nat
  | [] => 0
  | B :: Γ => if A = B then 0 else slot A Γ + 1

variable {A : F} {Γ Δ : Ctx}

theorem slot_spec (h : A ∈ Γ) : Γ[slot A Γ]? = some A := by
  induction Γ with
  | nil => contradiction
  | cons B Γ ih =>
    by_cases e : A = B
    · subst B; simp [slot]
    · simp [slot, e, ih ((List.mem_cons.mp h).resolve_left e)]

theorem slot_test : Γ[slot A Γ]? = some A ↔ A ∈ Γ :=
  ⟨List.mem_of_getElem?, slot_spec⟩

def containsAt (Γ : Ctx) (A : F) := decide (Γ[slot A Γ]? = some A)

theorem containsAt_iff : containsAt Γ A = true ↔ A ∈ Γ := by
  rw [containsAt, decide_eq_true_eq, slot_test]

def selectable (Γ Δ : Ctx) := Δ.all (containsAt Γ)

theorem selectable_iff : selectable Γ Δ = true ↔ ∀ A ∈ Δ, A ∈ Γ := by
  simp only [selectable, List.all_eq_true, containsAt_iff]

inductive Aligned {α : Type} (R : F → α → Prop) : Ctx → List α → Prop where
  | nil : Aligned R [] []
  | cons {A : F} {x : α} {Γ : Ctx} {xs : List α} :
      R A x → Aligned R Γ xs → Aligned R (A :: Γ) (x :: xs)

def selectEvidence {α : Type} (Γ Δ : Ctx) (data : List α) : Option (List α) :=
  Δ.mapM (fun A => data[slot A Γ]?)

theorem selectEvidence_spec {α : Type} {data : List α} {R : F → α → Prop}
    (h : Aligned R Γ data) (ok : selectable Γ Δ = true) :
    ∃ out, selectEvidence Γ Δ data = some out ∧ Aligned R Δ out := by
  have get {B : F} (hb : B ∈ Γ) : ∃ x, data[slot B Γ]? = some x ∧ R B x := by
    suffices ∀ i, Γ[i]? = some B → ∃ x, data[i]? = some x ∧ R B x from
      this _ (slot_spec hb)
    clear hb ok
    induction h with
    | nil => simp
    | cons rel _ ih =>
      intro i
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        rintro rfl
        exact ⟨_,rfl,rel⟩
      | succ i => exact ih i
  rw [selectable_iff] at ok
  induction Δ with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons B Δ ih =>
    obtain ⟨x,hx,hb⟩ := get (ok B (List.mem_cons_self ..))
    obtain ⟨out,ho,hr⟩ := ih (fun C hc => ok C (List.mem_cons_of_mem _ hc))
    refine ⟨x :: out,?_,.cons hb hr⟩
    simp [selectEvidence] at ho ⊢
    simp [hx,ho]

end TimeTravelZF.Aux
