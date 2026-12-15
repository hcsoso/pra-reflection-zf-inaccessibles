import TimeTravelZF.SetSyntax

set_option autoImplicit false

/-! The ZF axioms are formulas in the pure language with equality and membership.
Each schema instance records its matrix and the number of object parameters. -/

namespace TimeTravelZF.ZF

universe u

namespace Formula

/-- Universal quantification of the first variable. -/
def all (A : Formula) : Formula :=
  .neg (.ex (.neg A))

/-- Material implication. -/
def imp (A B : Formula) : Formula :=
  .neg (.conj A (.neg B))

/-- The conjunction of the two material implications. -/
def iff (A B : Formula) : Formula :=
  .conj (A.imp B) (B.imp A)

/-- Disjunction in terms of negation and conjunction. -/
def disj (A B : Formula) : Formula :=
  .neg (.conj (.neg A) (.neg B))

/-- Universally quantify the first `n` free variable slots. -/
def close : Nat → Formula → Formula
  | 0, A => A
  | n + 1, A => close n (A.all)

@[simp] theorem scoped_all (n : Nat) (A : Formula) : Scoped n A.all ↔ Scoped (n + 1) A := by
  simp [all]

@[simp] theorem scoped_imp (n : Nat) (A B : Formula) :
    Scoped n (A.imp B) ↔ Scoped n A ∧ Scoped n B := by
  simp [imp]

@[simp] theorem scoped_iff (n : Nat) (A B : Formula) :
    Scoped n (A.iff B) ↔ Scoped n A ∧ Scoped n B := by
  simp [iff, and_comm]

@[simp] theorem scoped_disj (n : Nat) (A B : Formula) :
    Scoped n (A.disj B) ↔ Scoped n A ∧ Scoped n B := by
  simp [disj]

@[simp] theorem scoped_close (m n : Nat) (A : Formula) :
    Scoped m (close n A) ↔ Scoped (m + n) A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => simp only [close, ih, scoped_all, Nat.add_succ]

variable {α : Type u}

theorem holds_all (R : α → α → Prop) (ρ : Nat → α) (A : Formula) :
    Holds R ρ A.all ↔ ∀ x, Holds R (push x ρ) A := by
  classical
  simp [all, Holds]

theorem holds_imp (R : α → α → Prop) (ρ : Nat → α) (A B : Formula) :
    Holds R ρ (A.imp B) ↔ (Holds R ρ A → Holds R ρ B) := by
  classical
  simp [imp, Holds]

theorem holds_iff (R : α → α → Prop) (ρ : Nat → α) (A B : Formula) :
    Holds R ρ (A.iff B) ↔ (Holds R ρ A ↔ Holds R ρ B) := by
  simp only [iff, Holds, holds_imp]
  exact iff_iff_implies_and_implies.symm

theorem holds_disj (R : α → α → Prop) (ρ : Nat → α) (A B : Formula) :
    Holds R ρ (A.disj B) ↔ Holds R ρ A ∨ Holds R ρ B := by
  classical
  by_cases h : Holds R ρ A <;> simp [disj, Holds, h]

theorem holds_close (R : α → α → Prop) (ρ : Nat → α) (n : Nat) (A : Formula) (h : Scoped n A) :
    Holds R ρ (close n A) ↔ ∀ τ, Holds R τ A := by
  induction n generalizing A with
  | zero =>
    constructor
    · intro hρ τ
      exact (holds_congr R h (by omega)).mp hρ
    · exact fun hAll ↦ hAll ρ
  | succ n ih =>
    rw [close, ih A.all ((scoped_all n A).mpr h)]
    simp only [holds_all]
    constructor
    · intro hAll τ
      have recover : push (τ 0) (fun i ↦ τ (i + 1)) = τ := by
        funext i
        cases i <;> rfl
      rw [← recover]
      exact hAll _ _
    · exact fun hAll τ x ↦ hAll (push x τ)

end Formula

open Formula

/-- Sets with the same elements are equal. -/
def extensionality : Formula :=
  all (all ((all ((mem 0 2).iff (mem 0 1))).imp (eq 1 0)))

/-- An empty set exists. -/
def empty : Formula :=
  ex (all (.neg (mem 0 1)))

/-- Any two sets have a pair. -/
def pairing : Formula :=
  all (all (ex (all ((mem 0 1).iff ((eq 0 3).disj (eq 0 2))))))

/-- Every set has a union. -/
def union : Formula :=
  all (ex (all ((mem 0 1).iff (ex (.conj (mem 0 3) (mem 1 0))))))

/-- Every set has a power set. -/
def powerSet : Formula :=
  all (ex (all ((mem 0 1).iff (all ((mem 0 1).imp (mem 0 3))))))

/-- Some set contains an empty set and is closed under the von Neumann successor. -/
def infinity : Formula :=
  let containsEmpty := ex (.conj (mem 0 1) (all (.neg (mem 0 1))))
  let containsSuccessors :=
    all ((mem 0 1).imp (ex (.conj (mem 0 2) (all ((mem 0 1).iff ((mem 0 2).disj (eq 0 2)))))))
  ex (.conj containsEmpty containsSuccessors)

/-- Every nonempty set has an element disjoint from it. -/
def regularity : Formula :=
  all ((ex (mem 0 1)).imp (ex (.conj (mem 0 1) (.neg (ex (.conj (mem 0 2) (mem 0 1)))))))

-- The displayed variable lists in the schema definitions begin at index zero.
private def separationRename : Nat → Nat :=
  push 0 (fun k ↦ k + 3)

/-- The Separation matrix `A` uses the variable list `[x, parameters]`. Its occurrence
under the quantifiers for the source, subset and element uses `[x, b, a, parameters]`. -/
def separationTemplate (A : Formula) : Formula :=
  all (ex (all ((mem 0 1).iff (.conj (mem 0 2) (A.rename separationRename)))))

private def replacementWitnessRename : Nat → Nat :=
  push 1 (push 0 (fun k ↦ k + 3))

private def replacementUniquenessRename : Nat → Nat :=
  push 2 (push 0 (fun k ↦ k + 4))

private def replacementImageRename : Nat → Nat :=
  push 0 (push 1 (fun k ↦ k + 4))

/-- The Replacement matrix `A` uses `[x, y, parameters]` for the input and output.
The premise requires exactly one output for each element of the source `a`.
The respective occurrences of `A` use `[y, x, a, parameters]`, `[z, y, x, a, parameters]`
with `z` as the competing output, and `[x, y, b, a, parameters]` for the image `b`. -/
def replacementTemplate (A : Formula) : Formula :=
  let totalAndUnique := all ((mem 0 1).imp (ex
    (.conj (A.rename replacementWitnessRename)
      (all ((A.rename replacementUniquenessRename).imp (eq 0 1))))))
  let image := ex (all ((mem 0 1).iff (ex (.conj (mem 0 3) (A.rename replacementImageRename)))))
  all (totalAndUnique.imp image)

theorem scoped_separationTemplate {n : Nat} {A : Formula} (h : Scoped (n + 1) A) :
    Scoped n (separationTemplate A) := by
  have matrix : Scoped (n + 3) (A.rename separationRename) := by
    apply scoped_rename h
    intro i hi
    cases i <;> simp [separationRename] <;> omega
  simp [separationTemplate, matrix]

theorem scoped_replacementTemplate {n : Nat} {A : Formula} (h : Scoped (n + 2) A) :
    Scoped n (replacementTemplate A) := by
  have witness : Scoped (n + 3) (A.rename replacementWitnessRename) := by
    apply scoped_rename h
    intro i hi
    cases i with
    | zero => simp [replacementWitnessRename]
    | succ i => cases i <;> simp [replacementWitnessRename] <;> omega
  have unique : Scoped (n + 4) (A.rename replacementUniquenessRename) := by
    apply scoped_rename h
    intro i hi
    cases i with
    | zero => simp [replacementUniquenessRename]
    | succ i => cases i <;> simp [replacementUniquenessRename] <;> omega
  have image : Scoped (n + 4) (A.rename replacementImageRename) := by
    apply scoped_rename h
    intro i hi
    cases i with
    | zero => simp [replacementImageRename]
    | succ i => cases i <;> simp [replacementImageRename] <;> omega
  simp [replacementTemplate, witness, unique, image]

theorem holds_separationTemplate {α : Type u} (R : α → α → Prop) (ρ : Nat → α) (A : Formula) :
    Holds R ρ (separationTemplate A) ↔
      ∀ a, ∃ b, ∀ x, R x b ↔ R x a ∧ Holds R (push x ρ) A := by
  have assignment (x b a : α) : push x (push b (push a ρ)) ∘ separationRename = push x ρ := by
    funext i
    cases i <;> rfl
  simp only [separationTemplate, holds_all, holds_iff, Holds, holds_rename, assignment,
    push_zero, push_succ]

theorem holds_replacementTemplate {α : Type u} (R : α → α → Prop) (ρ : Nat → α)
    (A : Formula) :
    Holds R ρ (replacementTemplate A) ↔
      ∀ a, (∀ x, R x a → ∃ y, Holds R (push x (push y ρ)) A ∧
        ∀ z, Holds R (push x (push z ρ)) A → z = y) →
        ∃ b, ∀ y, R y b ↔ ∃ x, R x a ∧ Holds R (push x (push y ρ)) A := by
  have witness (y x a : α) :
      push y (push x (push a ρ)) ∘ replacementWitnessRename = push x (push y ρ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have unique (z y x a : α) :
      push z (push y (push x (push a ρ))) ∘ replacementUniquenessRename = push x (push z ρ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have image (x y b a : α) :
      push x (push y (push b (push a ρ))) ∘ replacementImageRename = push x (push y ρ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  simp only [replacementTemplate, holds_all, holds_iff, holds_imp, Holds, holds_rename,
    witness, unique, image, push_zero, push_succ]

/-- A ZF axiom name, including the arity and matrix for each schema instance. -/
inductive AxiomInstance where
  | extensionality
  | empty
  | pairing
  | union
  | powerSet
  | infinity
  | regularity
  | separation (n : Nat) (A : Formula)
  | replacement (n : Nat) (A : Formula)
  deriving DecidableEq, Repr

namespace AxiomInstance

/-- The schema matrix may use its distinguished variables and the declared parameters. -/
def WellScoped : AxiomInstance → Prop
  | .separation n A => Scoped (n + 1) A
  | .replacement n A => Scoped (n + 2) A
  | _ => True

instance (I : AxiomInstance) : Decidable I.WellScoped := by
  cases I <;> (unfold WellScoped; infer_instance)

/-- Render an axiom, universally quantifying all declared parameter slots. -/
def formula : AxiomInstance → Formula
  | .extensionality => ZF.extensionality
  | .empty => ZF.empty
  | .pairing => ZF.pairing
  | .union => ZF.union
  | .powerSet => ZF.powerSet
  | .infinity => ZF.infinity
  | .regularity => ZF.regularity
  | .separation n A => close n (separationTemplate A)
  | .replacement n A => close n (replacementTemplate A)

theorem scoped_formula {I : AxiomInstance} (h : I.WellScoped) : Scoped 0 I.formula := by
  cases I with
  | separation n A =>
    change Scoped (n + 1) A at h
    simpa [formula] using scoped_separationTemplate h
  | replacement n A =>
    change Scoped (n + 2) A at h
    simpa [formula] using scoped_replacementTemplate h
  | _ => decide

end AxiomInstance
end TimeTravelZF.ZF
