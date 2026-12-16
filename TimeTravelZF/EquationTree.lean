import TimeTravelZF.CalculationSound

/-! First-order equation certificates. The endpoints of each intermediate
calculation are explicit. A certificate may use dummy variables internally,
so the checker tests the equations and hypotheses without imposing a new
scope restriction on intermediate terms. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

inductive Equation where
  | hyp
  | refl
  | symm (proof : Equation)
  | trans (mid : Num) (left right : Equation)
  | succ (left right : Num) (proof : Equation)
  | inject (proof : Equation)
  | add (a b c d : Num) (left right : Equation)
  | mul (a b c d : Num) (left right : Equation)
  | addZero (a : Num)
  | addSucc (a b : Num)
  | mulZero (a : Num)
  | mulSucc (a b : Num)
  deriving DecidableEq

variable {Γ : Ctx} {a b : Num}

def Calculation.erase : {a b : Num} → Calculation Γ a b → Equation
  | _, _, .hyp _ => .hyp
  | _, _, .refl _ => .refl
  | _, _, .symm e => .symm e.erase
  | _, _, @Calculation.trans _ _ c _ l r => .trans c l.erase r.erase
  | _, _, @Calculation.succ _ x y e => .succ x y e.erase
  | _, _, .inject e => .inject e.erase
  | _, _, @Calculation.add _ x y z w l r => .add x y z w l.erase r.erase
  | _, _, @Calculation.mul _ x y z w l r => .mul x y z w l.erase r.erase
  | _, _, .addZero x => .addZero x
  | _, _, .addSucc x y => .addSucc x y
  | _, _, .mulZero x => .mulZero x
  | _, _, .mulSucc x y => .mulSucc x y

def Equation.check (Γ : Ctx) : Equation → Num → Num → Bool
  | .hyp, a, b => decide (numEq a b ∈ Γ)
  | .refl, a, b => decide (a = b)
  | .symm e, a, b => check Γ e b a
  | .trans c l r, a, b => check Γ l a c && check Γ r c b
  | .succ x y e, a, b => decide (a = .succ x ∧ b = .succ y) && check Γ e x y
  | .inject e, a, b => check Γ e (.succ a) (.succ b)
  | .add x y z w l r, a, b =>
    decide (a = .add x z ∧ b = .add y w) && check Γ l x y && check Γ r z w
  | .mul x y z w l r, a, b =>
    decide (a = .mul x z ∧ b = .mul y w) && check Γ l x y && check Γ r z w
  | .addZero x, a, b => decide (a = .add x .zero ∧ b = x)
  | .addSucc x y, a, b => decide (a = .add x (.succ y) ∧ b = .succ (.add x y))
  | .mulZero x, a, b => decide (a = .mul x .zero ∧ b = .zero)
  | .mulSucc x y, a, b => decide (a = .mul x (.succ y) ∧ b = .add (.mul x y) x)

theorem Calculation.checked (e : Calculation Γ a b) : e.erase.check Γ a b = true := by
  induction e <;> simp_all [erase, Equation.check]

def Equation.restore (e : Equation) {a b : Num} (h : e.check Γ a b = true) :
    Calculation Γ a b := by
  cases e <;> simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  case hyp => exact .hyp h
  case refl => subst b; exact .refl a
  case symm e => exact .symm (restore e h)
  case trans c l r => exact .trans (restore l h.1) (restore r h.2)
  case succ x y e =>
    obtain ⟨⟨rfl,rfl⟩,he⟩ := h
    exact .succ (restore e he)
  case inject e => exact .inject (restore e h)
  case add x y z w l r =>
    obtain ⟨⟨⟨rfl,rfl⟩,hl⟩,hr⟩ := h
    exact .add (restore l hl) (restore r hr)
  case mul x y z w l r =>
    obtain ⟨⟨⟨rfl,rfl⟩,hl⟩,hr⟩ := h
    exact .mul (restore l hl) (restore r hr)
  case addZero x => obtain ⟨rfl,rfl⟩ := h; exact .addZero _
  case addSucc x y => obtain ⟨rfl,rfl⟩ := h; exact .addSucc x y
  case mulZero x => obtain ⟨rfl,rfl⟩ := h; exact .mulZero x
  case mulSucc x y => obtain ⟨rfl,rfl⟩ := h; exact .mulSucc x y

theorem Equation.sound (e : Equation) (h : e.check Γ a b = true) (ρ : List Nat)
    (ok : ∀ i j, numEq i j ∈ Γ → i.eval ρ = j.eval ρ) : a.eval ρ = b.eval ρ :=
  (e.restore h).sound ρ ok

end TimeTravelZF.Aux
