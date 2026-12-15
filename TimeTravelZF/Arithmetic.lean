import Init

/-!
# Primitive recursive programs and proof objects

Adapted from the arithmetic kernel of hcsoso/finite-order-bms-lean at
85d2b21de503149917622eb8feb897254644207e (PrimitiveRecursive, PRLogic and PRA).
Here we retain just the general arithmetic language and inference rules.
-/

set_option autoImplicit true


/-! Finite first-order descriptions of primitive recursive schedules.
The recursion argument is first. Its predecessor and the previous result are
the first two inputs of the step, followed by the unchanged parameters. -/

namespace TimeTravelZF.Arithmetic

mutual
  inductive Program : Nat → Type where
    | zero (arity : Nat) : Program arity
    | succ : Program 1
    | proj (i : Fin n) : Program n
    | comp : Program m → Arguments n m → Program n
    | recNat : Program n → Program (n + 2) → Program (n + 1)

  inductive Arguments : Nat → Nat → Type where
    | nil : Arguments n 0
    | cons : Program n → Arguments n m → Arguments n (m + 1)
end

mutual
  def Program.eval : {n : Nat} → Program n → (Fin n → Nat) → Nat
    | _, .zero _, _ => 0
    | _, .succ, x => (x 0).succ
    | _, .proj i, x => x i
    | _, .comp f args, x => f.eval (args.eval x)
    | _, .recNat base step, x =>
      let params := fun i ↦ x i.succ
      Nat.rec (base.eval params)
        (fun j last ↦ step.eval (Fin.cases j (Fin.cases last params))) (x 0)

  def Arguments.eval : {n m : Nat} → Arguments n m → (Fin n → Nat) → Fin m → Nat
    | _, _, .nil, _ => Fin.elim0
    | _, _, .cons f fs, x => Fin.cases (f.eval x) (fs.eval x)
end

def Program.apply₁ (f : Program 1) (a : Program n) : Program n :=
  .comp f (.cons a .nil)

def Program.apply₂ (f : Program 2) (a b : Program n) : Program n :=
  .comp f (.cons a (.cons b .nil))

def Program.apply₃ (f : Program 3) (a b c : Program n) : Program n :=
  .comp f (.cons a (.cons b (.cons c .nil)))

namespace PRLogic

/-- Terms have de Bruijn variables and arity-checked program applications. -/
inductive Term (n : Nat) where
  | var : Fin n → Term n
  | app : Program m → (Fin m → Term n) → Term n

namespace Term

def rename (ρ : Fin n → Fin m) : Term n → Term m
  | .var i => .var (ρ i)
  | .app f args => .app f (fun i ↦ rename ρ (args i))

def subst (σ : Fin n → Term m) : Term n → Term m
  | .var i => σ i
  | .app f args => .app f (fun i ↦ subst σ (args i))

def zero : Term n := .app (.zero 0) Fin.elim0

def one : Term n := .app .succ (Fin.cases zero Fin.elim0)

def unary (f : Program 1) (x : Term n) : Term n :=
  .app f (Fin.cases x Fin.elim0)

def ternary (f : Program 3) (x y z : Term n) : Term n :=
  .app f (Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0)))

@[simp] theorem rename_unary (ρ : Fin n → Fin m) (f : Program 1) (x : Term n) :
    (unary f x).rename ρ = unary f (x.rename ρ) := by
  simp only [unary, rename]
  congr
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.elim0 i) i
  simp only [Fin.cases_zero]

@[simp] theorem rename_ternary (ρ : Fin n → Fin m) (f : Program 3) (x y z : Term n) :
    (ternary f x y z).rename ρ = ternary f (x.rename ρ) (y.rename ρ) (z.rename ρ) := by
  simp only [ternary, rename]
  congr
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i))) i <;>
    simp only [Fin.cases_zero, Fin.cases_succ]

@[simp] theorem subst_unary (σ : Fin n → Term m) (f : Program 1) (x : Term n) :
    (unary f x).subst σ = unary f (x.subst σ) := by
  simp only [unary, subst]
  congr
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.elim0 i) i
  simp only [Fin.cases_zero]

@[simp] theorem subst_ternary (σ : Fin n → Term m) (f : Program 3) (x y z : Term n) :
    (ternary f x y z).subst σ = ternary f (x.subst σ) (y.subst σ) (z.subst σ) := by
  simp only [ternary, subst]
  congr
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i ↦ Fin.elim0 i))) i <;>
    simp only [Fin.cases_zero, Fin.cases_succ]

@[simp] theorem rename_zero (ρ : Fin n → Fin m) : (zero : Term n).rename ρ = zero := by
  unfold zero rename
  congr
  funext i
  exact Fin.elim0 i

@[simp] theorem subst_zero (σ : Fin n → Term m) : (zero : Term n).subst σ = zero := by
  unfold zero subst
  congr
  funext i
  exact Fin.elim0 i

@[simp] theorem rename_one (ρ : Fin n → Fin m) : (one : Term n).rename ρ = one := by
  change (unary Program.succ zero).rename ρ = one
  rw [rename_unary, rename_zero]
  rfl

@[simp] theorem subst_one (σ : Fin n → Term m) : (one : Term n).subst σ = one := by
  change (unary Program.succ zero).subst σ = one
  rw [subst_unary, subst_zero]
  rfl

end Term

/-- Formulas in the first-order fragment used by the consistency inference. -/
inductive Formula : Nat → Type where
  | falsum : Formula n
  | eq : Term n → Term n → Formula n
  | conj : Formula n → Formula n → Formula n
  | imp : Formula n → Formula n → Formula n
  | all : Formula (n + 1) → Formula n
  | ex : Formula (n + 1) → Formula n

namespace Formula

def rename : (Fin n → Fin m) → Formula n → Formula m
  | _, .falsum => .falsum
  | ρ, .eq a b => .eq (a.rename ρ) (b.rename ρ)
  | ρ, .conj A B => .conj (A.rename ρ) (B.rename ρ)
  | ρ, .imp A B => .imp (A.rename ρ) (B.rename ρ)
  | ρ, .all A => .all (A.rename (Fin.cases 0 (fun i ↦ (ρ i).succ)))
  | ρ, .ex A => .ex (A.rename (Fin.cases 0 (fun i ↦ (ρ i).succ)))

def subst : (Fin n → Term m) → Formula n → Formula m
  | _, .falsum => .falsum
  | σ, .eq a b => .eq (a.subst σ) (b.subst σ)
  | σ, .conj A B => .conj (A.subst σ) (B.subst σ)
  | σ, .imp A B => .imp (A.subst σ) (B.subst σ)
  | σ, .all A => .all (A.subst (Fin.cases (.var 0) (fun i ↦ (σ i).rename Fin.succ)))
  | σ, .ex A => .ex (A.subst (Fin.cases (.var 0) (fun i ↦ (σ i).rename Fin.succ)))

def weaken (A : Formula n) : Formula (n + 1) := A.rename Fin.succ

def instantiate (A : Formula (n + 1)) (e : Term n) : Formula n :=
  A.subst (Fin.cases e Term.var)

def neg (A : Formula n) : Formula n := .imp A .falsum

end Formula

/-- An assumption position distinguishes repeated formulas. -/
inductive Position {n : Nat} : List (Formula n) → Formula n → Type where
  | zero : Position (A :: Δ) A
  | succ : Position Δ A → Position (B :: Δ) A

/-- First-order natural deduction, with structural eigenvariable conditions. -/
inductive Derivation : {n : Nat} → List (Formula n) → Formula n → Type where
  | premise : Position Δ A → Derivation Δ A
  | impIntro : Derivation (A :: Δ) B → Derivation Δ (.imp A B)
  | impElim : Derivation Δ (.imp A B) → Derivation Δ A → Derivation Δ B
  | conjLeft : Derivation Δ (.conj A B) → Derivation Δ A
  | conjRight : Derivation Δ (.conj A B) → Derivation Δ B
  | allIntro : Derivation (Δ.map Formula.weaken) A → Derivation Δ (.all A)
  | allElim (e : Term n) : Derivation (n := n) Δ (.all A) → Derivation Δ (A.instantiate e)
  | exElim : Derivation Δ (.ex A) → Derivation (A :: Δ.map Formula.weaken) B.weaken →
      Derivation Δ B

end PRLogic

open PRLogic

namespace PRA

def argumentTerms (xs : Fin n → Term k) :
    {m : Nat} → Arguments n m → Fin m → Term k
  | _, .nil => Fin.elim0
  | _, .cons f fs => Fin.cases (.app f xs) (argumentTerms xs fs)

/-- One defining equation, with arbitrary terms substituted for its parameters. -/
inductive Equation : Formula k → Type where
  | zero (xs : Fin n → Term k) : Equation (.eq (.app (.zero n) xs) .zero)
  | proj (i : Fin n) (xs : Fin n → Term k) : Equation (.eq (.app (.proj i) xs) (xs i))
  | comp (f : Program m) (gs : Arguments n m) (xs : Fin n → Term k) :
      Equation (.eq (.app (.comp f gs) xs) (.app f (argumentTerms xs gs)))
  | recZero (base : Program n) (step : Program (n + 2)) (xs : Fin n → Term k) :
      Equation (.eq (.app (.recNat base step) (Fin.cases .zero xs)) (.app base xs))
  | recSucc (base : Program n) (step : Program (n + 2)) (xs : Fin n → Term k) (t : Term k) :
      Equation (.eq (.app (.recNat base step) (Fin.cases (.unary .succ t) xs))
        (.app step (Fin.cases t (Fin.cases (.app (.recNat base step) (Fin.cases t xs)) xs))))

inductive QuantifierFree : Formula n → Prop where
  | falsum : QuantifierFree .falsum
  | eq (x y : Term n) : QuantifierFree (.eq x y)
  | imp : QuantifierFree A → QuantifierFree B → QuantifierFree (.imp A B)
  | conj : QuantifierFree A → QuantifierFree B → QuantifierFree (.conj A B)

/-- Replace the induction variable by its successor, retaining the other variables. -/
def atSuccessor (A : Formula (n+1)) : Formula (n+1) :=
  A.subst (Fin.cases (.unary .succ (.var 0)) (fun i ↦ .var i.succ))

/-- Natural deduction for first-order PRA with equality and all PR function symbols. -/
inductive Proof : {n : Nat} → List (Formula n) → Formula n → Type where
  | logical : Derivation Δ A → Proof Δ A
  | equation : Equation A → Proof Δ A
  | impIntro : Proof (A :: Δ) B → Proof Δ (.imp A B)
  | impElim : Proof Δ (.imp A B) → Proof Δ A → Proof Δ B
  | absurd : Proof Δ .falsum → Proof Δ A
  | peirce : Proof Δ (.imp (.imp (.imp A B) A) A)
  | conjIntro : Proof Δ A → Proof Δ B → Proof Δ (.conj A B)
  | conjLeft : Proof Δ (.conj A B) → Proof Δ A
  | conjRight : Proof Δ (.conj A B) → Proof Δ B
  | allIntro : Proof (Δ.map Formula.weaken) A → Proof Δ (.all A)
  | allElim (t : Term n) : Proof (n := n) Δ (.all A) → Proof Δ (A.instantiate t)
  | exIntro (t : Term n) : Proof (n := n) Δ (A.instantiate t) → Proof Δ (.ex A)
  | exElim : Proof Δ (.ex A) → Proof (A :: Δ.map Formula.weaken) B.weaken → Proof Δ B
  | refl (t : Term n) : Proof Δ (.eq t t)
  | replace (A : Formula (n+1)) : Proof Δ (.eq x y) →
      Proof Δ (A.instantiate x) → Proof Δ (A.instantiate y)
  | succNotZero (x : Term n) : Proof Δ (.imp (.eq (.unary .succ x) .zero) .falsum)
  | succInj (x y : Term n) : Proof Δ (.imp (.eq (.unary .succ x) (.unary .succ y)) (.eq x y))
  | induction (A : Formula (n+1)) : QuantifierFree A → Proof Δ (A.instantiate .zero) →
      Proof (Δ.map Formula.weaken) (.imp A (atSuccessor A)) → Proof Δ (.all A)

end PRA
end TimeTravelZF.Arithmetic
