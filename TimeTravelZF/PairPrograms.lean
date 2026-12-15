import TimeTravelZF.NumberTerms
import TimeTravelZF.Pairing

/-!
# Primitive recursive programs for square pairing

The decoder finds the largest square at most the input by primitive recursion on a
search bound. We prove the evaluation equations in Lean for the actual arithmetic
programs. These equations are distinct from derivations in the object language of PRA.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program

open Stopping Coding

/-- Inputs are the test, the value at zero and the value at a positive argument.
The step has two extra slots for the predecessor and previous output. -/
def ifZero : Program 3 := .recNat (.proj 0) (.proj 3)

theorem eval_ifZero (t a b : Nat) :
    ifZero.eval (three t a b) = if t = 0 then a else b := by
  cases t <;> rfl

variable {m : Nat}

def ifLt (x y a b : Program m) : Program m := ifZero.apply₃ (sub.apply₂ y x) b a

theorem eval_ifLt (x y a b : Program m) (ρ : Fin m → Nat) :
    (ifLt x y a b).eval ρ = if x.eval ρ < y.eval ρ then a.eval ρ else b.eval ρ := by
  change ifZero.eval (three (sub.eval (two (y.eval ρ) (x.eval ρ))) (b.eval ρ) (a.eval ρ)) = _
  rw [eval_ifZero, eval_sub]
  split <;> split <;> first | rfl | omega

private theorem evalPlus (a b : Program m) (ρ : Fin m → Nat) :
    (add.apply₂ a b).eval ρ = a.eval ρ + b.eval ρ := eval_add _ _

private theorem evalMinus (a b : Program m) (ρ : Fin m → Nat) :
    (sub.apply₂ a b).eval ρ = a.eval ρ - b.eval ρ := eval_sub _ _

private def square (a : Program m) : Program m := mul.apply₂ a a

private theorem evalSquare (a : Program m) (ρ : Fin m → Nat) :
    (square a).eval ρ = a.eval ρ * a.eval ρ := eval_mul _ _

def pairCode : Program 2 :=
  let x : Program 2 := .proj 0
  let y : Program 2 := .proj 1
  ifLt x y (add.apply₂ (square y) x) (add.apply₂ (add.apply₂ (square x) x) y)

def nodeCode : Program 2 := succ.apply₁ pairCode

theorem eval_pairCode (x y : Nat) : pairCode.eval (two x y) = pair x y := by
  simp only [pairCode, eval_ifLt, evalPlus, evalSquare]
  rfl

theorem eval_nodeCode (x y : Nat) : nodeCode.eval (two x y) = node x y :=
  congrArg Nat.succ (eval_pairCode x y)

/-- The parameters are the limit and the number whose square root we seek. -/
private def search : Program 2 :=
  let candidate : Program 3 := succ.apply₁ (.proj 0)
  .recNat (.zero 1) (ifZero.apply₃ (sub.apply₂ (square candidate) (.proj 2))
    candidate (.proj 1))

private theorem search_succ (k n : Nat) :
    search.eval (two (k + 1) n) =
      if (k + 1) * (k + 1) ≤ n then k + 1 else search.eval (two k n) := by
  change ifZero.eval (three (sub.eval (two (mul.eval (two (k + 1) (k + 1))) n))
    (k + 1) (search.eval (two k n))) = _
  simp only [eval_ifZero, eval_sub, eval_mul, Nat.sub_eq_zero_iff_le]

private theorem search_spec (limit n : Nat) :
    let r := search.eval (two limit n)
    r * r ≤ n ∧ ∀ i, i ≤ limit → i * i ≤ n → i ≤ r := by
  induction limit with
  | zero =>
    change 0 * 0 ≤ n ∧ ∀ i, i ≤ 0 → i * i ≤ n → i ≤ 0
    exact ⟨Nat.zero_le _, fun _ hi _ ↦ hi⟩
  | succ k ih =>
    dsimp only
    rw [search_succ]
    split
    · exact ⟨by assumption, fun _ hi _ ↦ hi⟩
    · rename_i large
      refine ⟨ih.1, fun i hi fits ↦ ih.2 i ?_ fits⟩
      have ne : i ≠ k + 1 := fun e ↦ large (e ▸ fits)
      omega

def rootCode : Program 1 := search.apply₂ (.proj 0) (.proj 0)

theorem eval_rootCode (n k : Nat) (lower : k * k ≤ n) (upper : n < (k + 1) * (k + 1)) :
    rootCode.eval (Fin.cases n Fin.elim0) = k := by
  change search.eval (two n n) = k
  obtain ⟨fits, greatest⟩ := search_spec n n
  apply Nat.le_antisymm
  · by_cases h : k + 1 ≤ search.eval (two n n)
    · exact (Nat.not_le_of_lt upper (Nat.le_trans (Nat.mul_le_mul h h) fits)).elim
    · omega
  · exact greatest k (Nat.le_trans (Nat.le_mul_self _) lower) lower

private theorem root_pair (x y : Nat) :
    rootCode.eval (Fin.cases (pair x y) Fin.elim0) = if x < y then y else x := by
  unfold pair
  split <;> apply eval_rootCode
  all_goals try simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  all_goals omega

private def offset : Program 1 := sub.apply₂ (.proj 0) (square rootCode)

def leftCode : Program 1 := ifLt offset rootCode offset rootCode

def rightCode : Program 1 := ifLt offset rootCode rootCode (sub.apply₂ offset rootCode)

theorem eval_fields_pair (x y : Nat) :
    let ρ : Fin 1 → Nat := Fin.cases (pair x y) Fin.elim0
    leftCode.eval ρ = x ∧ rightCode.eval ρ = y := by
  have first : (proj (n := 1) 0).eval (Fin.cases (pair x y) Fin.elim0) = pair x y := rfl
  simp only [leftCode, rightCode, offset, eval_ifLt, evalMinus, evalSquare, root_pair, first]
  by_cases h : x < y
  · simp [pair, h]
  · have bound : ¬ x + y < x := by omega
    have d : x * x + x + y - x * x = x + y := by omega
    simp [pair, h, d, bound]

theorem eval_leftCode (n : Nat) : leftCode.eval (Fin.cases n Fin.elim0) = (unpair n).1 := by
  have h := (eval_fields_pair (unpair n).1 (unpair n).2).1
  rwa [pair_unpair] at h

theorem eval_rightCode (n : Nat) : rightCode.eval (Fin.cases n Fin.elim0) = (unpair n).2 := by
  have h := (eval_fields_pair (unpair n).1 (unpair n).2).2
  rwa [pair_unpair] at h

/-- For a nonempty tree the predecessor removes the offset used to reserve zero. -/
theorem eval_fields_node (x y : Nat) :
    let ρ : Fin 1 → Nat := Fin.cases (node x y) Fin.elim0
    (leftCode.apply₁ pred).eval ρ = x ∧ (rightCode.apply₁ pred).eval ρ = y :=
  eval_fields_pair x y

end TimeTravelZF.Arithmetic.Program
