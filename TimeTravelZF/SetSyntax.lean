import Std

set_option autoImplicit false

/-! Formulas in the language of set theory use de Bruijn indices. The index zero in the
body of a quantifier denotes its bound variable. Renaming and valuations both extend
under a binder by reserving this index. -/

namespace TimeTravelZF.ZF

universe u

/-- First-order formulas with equality and membership. -/
inductive Formula where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | neg (A : Formula)
  | conj (A B : Formula)
  | ex (A : Formula)
  deriving DecidableEq, Repr

/-- Prepend one value to an assignment indexed by de Bruijn indices. -/
def push {α : Type u} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i + 1 => ρ i

/-- Extend a renaming under a quantifier by fixing the newly bound variable. -/
def up (σ : Nat → Nat) : Nat → Nat :=
  push 0 (Nat.succ ∘ σ)

@[simp] theorem push_zero {α : Type u} (x : α) (ρ : Nat → α) : push x ρ 0 = x := rfl

@[simp] theorem push_succ {α : Type u} (x : α) (ρ : Nat → α) (i : Nat) :
    push x ρ (i + 1) = ρ i := rfl

@[simp] theorem up_zero (σ : Nat → Nat) : up σ 0 = 0 := rfl

@[simp] theorem up_succ (σ : Nat → Nat) (i : Nat) : up σ (i + 1) = σ i + 1 := rfl

@[simp] theorem up_id : up id = id := by
  funext i
  cases i <;> rfl

theorem up_comp (τ σ : Nat → Nat) : up (τ ∘ σ) = up τ ∘ up σ := by
  funext i
  cases i <;> rfl

theorem push_comp_up {α : Type u} (x : α) (ρ : Nat → α) (σ : Nat → Nat) :
    push x ρ ∘ up σ = push x (ρ ∘ σ) := by
  funext i
  cases i <;> rfl

namespace Formula

/-- The smallest context size that contains all free indices. -/
def freeBound : Formula → Nat
  | .eq i j | .mem i j => max (i + 1) (j + 1)
  | .neg A => freeBound A
  | .conj A B => max (freeBound A) (freeBound B)
  | .ex A => freeBound A - 1

/-- All free indices are strictly below the context size. -/
def Scoped (n : Nat) (A : Formula) : Prop :=
  A.freeBound ≤ n

instance (n : Nat) (A : Formula) : Decidable (Scoped n A) :=
  inferInstanceAs (Decidable (A.freeBound ≤ n))

@[simp] theorem scoped_eq (n i j : Nat) : Scoped n (.eq i j) ↔ i < n ∧ j < n := by
  simp only [Scoped, freeBound, Nat.max_le, Nat.succ_le_iff]

@[simp] theorem scoped_mem (n i j : Nat) : Scoped n (.mem i j) ↔ i < n ∧ j < n := by
  simp only [Scoped, freeBound, Nat.max_le, Nat.succ_le_iff]

@[simp] theorem scoped_neg (n : Nat) (A : Formula) : Scoped n (.neg A) ↔ Scoped n A := Iff.rfl

@[simp] theorem scoped_conj (n : Nat) (A B : Formula) :
    Scoped n (.conj A B) ↔ Scoped n A ∧ Scoped n B := by
  simp [Scoped, freeBound, Nat.max_le]

@[simp] theorem scoped_ex (n : Nat) (A : Formula) : Scoped n (.ex A) ↔ Scoped (n + 1) A := by
  simp only [Scoped, freeBound]
  omega

theorem scoped_mono {m n : Nat} {A : Formula} (h : Scoped m A) (hmn : m ≤ n) : Scoped n A :=
  Nat.le_trans h hmn

/-- Apply a renaming to free indices, avoiding capture by quantifiers. -/
def rename (σ : Nat → Nat) : Formula → Formula
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .neg A => .neg (rename σ A)
  | .conj A B => .conj (rename σ A) (rename σ B)
  | .ex A => .ex (rename (up σ) A)

/-- Shift free indices by one when adding a variable to the front of the context. -/
def lift (A : Formula) : Formula :=
  A.rename Nat.succ

/-- Replace the free index `i` by `j` within a context. -/
def subst (i j : Nat) (A : Formula) : Formula :=
  A.rename (fun k ↦ if k = i then j else k)

/-- Replace the first free variable by `j` in the outer context and remove its slot. -/
def instantiate (j : Nat) (A : Formula) : Formula :=
  A.rename (push j id)

@[simp] theorem rename_id (A : Formula) : A.rename id = A := by
  induction A <;> simp [rename, *]

theorem rename_comp (τ σ : Nat → Nat) (A : Formula) :
    (A.rename σ).rename τ = A.rename (τ ∘ σ) := by
  induction A generalizing τ σ with
  | eq | mem => rfl
  | neg A ih => simp only [rename, ih]
  | conj A B ihA ihB => simp only [rename, ihA, ihB]
  | ex A ih => simp only [rename, ih, up_comp]

theorem scoped_rename {m n : Nat} {A : Formula} {σ : Nat → Nat} (h : Scoped m A)
    (maps : ∀ i, i < m → σ i < n) : Scoped n (A.rename σ) := by
  induction A generalizing m n σ with
  | eq i j =>
    simp only [rename, scoped_eq] at h ⊢
    exact ⟨maps i h.1, maps j h.2⟩
  | mem i j =>
    simp only [rename, scoped_mem] at h ⊢
    exact ⟨maps i h.1, maps j h.2⟩
  | neg A ih =>
    simp only [rename, scoped_neg] at h ⊢
    exact ih h maps
  | conj A B ihA ihB =>
    simp only [rename, scoped_conj] at h ⊢
    exact ⟨ihA h.1 maps, ihB h.2 maps⟩
  | ex A ih =>
    simp only [rename, scoped_ex] at h ⊢
    apply ih h
    intro i hi
    cases i with
    | zero => exact Nat.succ_pos n
    | succ i => exact Nat.succ_lt_succ (maps i (Nat.lt_of_succ_lt_succ hi))

theorem scoped_lift {n : Nat} {A : Formula} (h : Scoped n A) : Scoped (n + 1) A.lift :=
  scoped_rename h (fun _ hi ↦ Nat.succ_lt_succ hi)

theorem scoped_subst {n i j : Nat} {A : Formula} (h : Scoped n A) (hj : j < n) :
    Scoped n (A.subst i j) := by
  apply scoped_rename h
  intro k hk
  split <;> assumption

theorem scoped_instantiate {n j : Nat} {A : Formula} (h : Scoped (n + 1) A) (hj : j < n) :
    Scoped n (A.instantiate j) := by
  apply scoped_rename h
  intro k hk
  cases k with
  | zero => exact hj
  | succ k => exact Nat.lt_of_succ_lt_succ hk

/-- Evaluate a formula using literal equality, the relation `R`, and a variable assignment. -/
def Holds {α : Type u} (R : α → α → Prop) (ρ : Nat → α) : Formula → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => R (ρ i) (ρ j)
  | .neg A => ¬ Holds R ρ A
  | .conj A B => Holds R ρ A ∧ Holds R ρ B
  | .ex A => ∃ x, Holds R (push x ρ) A

variable {α : Type u}

theorem holds_rename (R : α → α → Prop) (ρ : Nat → α) (σ : Nat → Nat) (A : Formula) :
    Holds R ρ (A.rename σ) ↔ Holds R (ρ ∘ σ) A := by
  induction A generalizing ρ σ with
  | eq | mem => rfl
  | neg A ih => simp only [Holds, rename, ih]
  | conj A B ihA ihB => simp only [Holds, rename, ihA, ihB]
  | ex A ih => simp only [Holds, rename, ih, push_comp_up]

theorem holds_lift (R : α → α → Prop) (ρ : Nat → α) (x : α) (A : Formula) :
    Holds R (push x ρ) A.lift ↔ Holds R ρ A :=
  holds_rename R (push x ρ) Nat.succ A

theorem holds_subst (R : α → α → Prop) (ρ : Nat → α) (i j : Nat) (A : Formula) :
    Holds R ρ (A.subst i j) ↔ Holds R (fun k ↦ if k = i then ρ j else ρ k) A := by
  have assign : (ρ ∘ fun k ↦ if k = i then j else k) =
      (fun k ↦ if k = i then ρ j else ρ k) := by
    funext k
    by_cases h : k = i <;> simp [h]
  rw [subst, holds_rename, assign]

theorem holds_subst_of_eq (R : α → α → Prop) (ρ : Nat → α) (i j : Nat) (A : Formula)
    (h : ρ i = ρ j) : Holds R ρ (A.subst i j) ↔ Holds R ρ A := by
  rw [holds_subst]
  have assign : (fun k ↦ if k = i then ρ j else ρ k) = ρ := by
    funext k
    by_cases hk : k = i <;> simp [hk, h]
  rw [assign]

theorem holds_instantiate (R : α → α → Prop) (ρ : Nat → α) (j : Nat) (A : Formula) :
    Holds R ρ (A.instantiate j) ↔ Holds R (push (ρ j) ρ) A := by
  have assign : ρ ∘ push j id = push (ρ j) ρ := by
    funext k
    cases k <;> rfl
  rw [instantiate, holds_rename, assign]

/-- Truth depends only on the variables in a context that scopes the formula. -/
theorem holds_congr (R : α → α → Prop) {ρ τ : Nat → α} {n : Nat} {A : Formula}
    (h : Scoped n A) (agree : ∀ i, i < n → ρ i = τ i) : Holds R ρ A ↔ Holds R τ A := by
  induction A generalizing n ρ τ with
  | eq i j =>
    simp only [scoped_eq] at h
    change (ρ i = ρ j) ↔ (τ i = τ j)
    rw [agree i h.1, agree j h.2]
  | mem i j =>
    simp only [scoped_mem] at h
    change R (ρ i) (ρ j) ↔ R (τ i) (τ j)
    rw [agree i h.1, agree j h.2]
  | neg A ih =>
    simp only [scoped_neg] at h
    simp only [Holds, ih h agree]
  | conj A B ihA ihB =>
    simp only [scoped_conj] at h
    simp only [Holds, ihA h.1 agree, ihB h.2 agree]
  | ex A ih =>
    simp only [scoped_ex] at h
    have extended (x : α) (i : Nat) (hi : i < n + 1) : push x ρ i = push x τ i := by
      cases i with
      | zero => rfl
      | succ i => exact agree i (Nat.lt_of_succ_lt_succ hi)
    simp only [Holds, ih h (extended _)]

end Formula
end TimeTravelZF.ZF
