import TimeTravelZF.Translation
import TimeTravelZF.OmegaEvaluation

/-!
# Semantic check of the translation into ZF

The calculation with terms and the tests of atoms apply to any represented numeral tuple.
An unbounded existential also ranges over every member of the chosen inductive set, so
reading an arbitrary witness back as a number uses external coverage. This is a semantic
check of the translation, separate from a syntactic proof transformation in PRA.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Omega.Numerals

open Formula

universe u
variable {α : Type u} {R : α → α → Prop} (M : Numerals R)

/-- Arithmetic variable `i` is at position `i+k`. Only the first `n` slots matter. -/
def Agrees (ρ : Nat → α) (xs : List Nat) (k n : Nat) : Prop :=
  ∀ i, i < n → ρ (i + k) = M.num (xs.getD i 0)

theorem value_iff (t : Signed.Term) (xs : List Nat) (ρ : Nat → α) (k z : Nat)
    (h : M.Agrees ρ xs k t.arity) :
    Holds R ρ (value k z t) ↔ ρ z = M.num (t.eval xs) := by
  induction t generalizing ρ k z with
  | var i =>
    simp only [value, Holds, Signed.Term.eval, h i (Nat.lt_succ_self i)]
  | zero => exact (holds_zero R ρ z).trans (M.zero_iff _)
  | succ t ih =>
    have sub (a : α) := ih (push a ρ) (k + 1) 0 (fun i hi ↦ h i hi)
    simp only [value, Holds, sub, holds_successor, push_zero, push_succ, Signed.Term.eval]
    constructor
    · rintro ⟨_, rfl, hs⟩
      exact (M.successor_iff _ _).mp hs
    · exact fun e ↦ ⟨_, rfl, (M.successor_iff _ _).mpr e⟩
  | add a b ia ib =>
    have left (x y : α) := ia (push y (push x ρ)) (k + 2) 1
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left a.arity b.arity)))
    have right (x y : α) := ib (push y (push x ρ)) (k + 2) 0
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right a.arity b.arity)))
    simp only [value, Holds, left, right, holds_add, push_zero, push_succ, Signed.Term.eval]
    constructor
    · rintro ⟨_, _, rfl, rfl, hs⟩
      exact (M.add_iff _ _ _).mp hs
    · exact fun e ↦ ⟨_, _, rfl, rfl, (M.add_iff _ _ _).mpr e⟩
  | mul a b ia ib =>
    have left (x y : α) := ia (push y (push x ρ)) (k + 2) 1
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left a.arity b.arity)))
    have right (x y : α) := ib (push y (push x ρ)) (k + 2) 0
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right a.arity b.arity)))
    simp only [value, Holds, left, right, holds_mul, push_zero, push_succ, Signed.Term.eval]
    constructor
    · rintro ⟨_, _, rfl, rfl, hs⟩
      exact (M.mul_iff _ _ _).mp hs
    · exact fun e ↦ ⟨_, _, rfl, rfl, (M.mul_iff _ _ _).mpr e⟩

theorem atom_iff (d : Signed.Atom) (xs : List Nat) (ρ : Nat → α)
    (h : M.Agrees ρ xs 0 d.arity) :
    Holds R ρ (atom d) ↔ d.test xs = true := by
  cases d with
  | eq a b | lt a b =>
    have left (x y : α) := M.value_iff a xs (push y (push x ρ)) 2 1
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left a.arity b.arity)))
    have right (x y : α) := M.value_iff b xs (push y (push x ρ)) 2 0
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right a.arity b.arity)))
    simp only [atom, Holds, left, right, push_zero, push_succ, Signed.Atom.test,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, rfl, rfl, test⟩
      first | exact M.injective test | exact (M.mem_iff _ _).mp test
    · intro test
      refine ⟨_, _, rfl, rfl, ?_⟩
      first | exact congrArg M.num test | exact (M.mem_iff _ _).mpr test

theorem numeral_iff (n : Nat) (ρ : Nat → α) :
    Holds R ρ (numeral n) ↔ ρ 0 = M.num n := by
  induction n generalizing ρ with
  | zero => exact (holds_zero R ρ 0).trans (M.zero_iff _)
  | succ n ih =>
    simp only [numeral, Holds, ih, holds_successor, push_zero, push_succ]
    constructor
    · rintro ⟨_, rfl, hs⟩
      exact (M.successor_iff _ _).mp hs
    · exact fun e ↦ ⟨_, rfl, (M.successor_iff _ _).mpr e⟩

/-- The head of `xs` is variable zero, with the previous environment after the tuple. -/
def assign (ρ : Nat → α) : List Nat → Nat → α
  | [] => ρ
  | x :: xs => push (M.num x) (assign ρ xs)

theorem assign_tail (ρ : Nat → α) (xs : List Nat) :
    M.assign ρ xs xs.length = ρ 0 := by
  induction xs <;> simp [assign, *]

theorem assign_agrees (ρ : Nat → α) (xs : List Nat) :
    M.Agrees (M.assign ρ xs) xs 0 xs.length := by
  induction xs with
  | nil => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem specialize_iff (ρ : Nat → α) (xs : List Nat) (b : Formula) :
    Holds R ρ (specialize xs b) ↔ Holds R (M.assign ρ xs) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [specialize, ih, Holds, M.numeral_iff, push_zero, assign]
    constructor
    · rintro ⟨_, rfl, hb⟩
      exact hb
    · exact fun hb ↦ ⟨_, rfl, hb⟩

/-- External standardness of the chosen object. This is an additional hypothesis. -/
def Covers (w : α) : Prop := ∀ a, R a w → ∃ n, a = M.num n

/-- A quantifier-free formula needs no coverage assumption. -/
def Required (w : α) : Signed.Formula → Prop
  | .atom _ => True
  | .neg a => Required w a
  | .conj a b => Required w a ∧ Required w b
  | .ex _ => M.Covers w

theorem required_of_covers {w : α} (cover : M.Covers w) (A : Signed.Formula) :
    M.Required w A := by
  induction A <;> simp only [Required, *, and_self]

theorem translate_iff (A : Signed.Formula) (xs : List Nat) (ρ : Nat → α) (w : Nat)
    (h : M.Agrees ρ xs 0 A.arity) (hw : InductiveSet R (ρ w))
    (hr : M.Required (ρ w) A) :
    Holds R ρ (translate w A) ↔ A.Holds xs := by
  induction A generalizing xs ρ w with
  | atom d => exact M.atom_iff d xs ρ h
  | neg a ih =>
    exact not_congr (ih xs ρ w h hw hr)
  | conj a b ia ib =>
    have left := ia xs ρ w
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left a.arity b.arity))) hw hr.1
    have right := ib xs ρ w
      (fun i hi ↦ h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right a.arity b.arity))) hw hr.2
    exact and_congr left right
  | ex a ih =>
    have cover : M.Covers (ρ w) := hr
    have child (x : Nat) := by
      have agree : M.Agrees (push (M.num x) ρ) (x :: xs) 0 a.arity := by
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact h i (by simp only [Signed.Formula.arity]; omega)
      exact ih (x :: xs) (push (M.num x) ρ) (w + 1) agree hw (M.required_of_covers cover a)
    simp only [translate, Holds, push_zero, push_succ, Signed.Formula.Holds]
    constructor
    · rintro ⟨u, hu, valid⟩
      obtain ⟨x, rfl⟩ := cover u hu
      exact ⟨x, (child x).mp valid⟩
    · rintro ⟨x, valid⟩
      exact ⟨M.num x, M.mem_inductive hw x, (child x).mpr valid⟩

/-- The sentence chooses its own least inductive set and binds any number of parameters.
Extensionality identifies the chosen set with the one used to state coverage. -/
theorem sentence_iff_of_required (A : Signed.Formula) (xs : List Nat) (ρ : Nat → α)
    (scope : A.arity ≤ xs.length) {w : α} (hw : LeastInductive R w) (hr : M.Required w A) :
    Holds R ρ (sentence A xs) ↔ A.Holds xs := by
  have tail : M.assign (push w ρ) xs xs.length = w := M.assign_tail (push w ρ) xs
  have agree : M.Agrees (M.assign (push w ρ) xs) xs 0 A.arity :=
    fun i hi ↦ M.assign_agrees _ _ i (Nat.lt_of_lt_of_le hi scope)
  have matrix := M.translate_iff A xs _ xs.length agree
    (by rw [tail]; exact hw.1) (by rw [tail]; exact hr)
  simp only [sentence, Holds, holds_leastInductive, push_zero, M.specialize_iff]
  constructor
  · rintro ⟨v, hv, test⟩
    have e : v = w := M.ext v w (fun u ↦ ⟨hv.2 w hw.1 u, hw.2 v hv.1 u⟩)
    subst v
    exact matrix.mp test
  · exact fun test ↦ ⟨w, hw, matrix.mpr test⟩

theorem sentence_iff (A : Signed.Formula) (xs : List Nat) (ρ : Nat → α)
    (scope : A.arity ≤ xs.length) {w : α} (hw : LeastInductive R w) (cover : M.Covers w) :
    Holds R ρ (sentence A xs) ↔ A.Holds xs :=
  M.sentence_iff_of_required A xs ρ scope hw (M.required_of_covers cover A)

end TimeTravelZF.ZF.Omega.Numerals
