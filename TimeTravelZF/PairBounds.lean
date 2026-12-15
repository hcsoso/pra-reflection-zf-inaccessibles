import TimeTravelZF.Pairing

/-! Coordinate bounds for the square pairing used in numerical syntax codes. -/

set_option autoImplicit false

namespace TimeTravelZF.Coding

theorem sum_le_pair (x y : Nat) : x + y ≤ pair x y := by
  unfold pair
  split
  · have square := Nat.le_mul_self y
    omega
  · omega

private theorem left_step (x y : Nat) : pair x y < pair (x + 1) y := by
  by_cases h : x < y
  · by_cases k : x + 1 < y
    · rw [pair, pair, ite_eq_left h, ite_eq_left k]
      omega
    · have e : y = x + 1 := by omega
      subst y
      rw [pair, pair, ite_eq_left h, ite_eq_right k]
      omega
  · have k : ¬ x + 1 < y := by omega
    have square : x * x ≤ (x + 1) * (x + 1) := Nat.mul_le_mul (Nat.le_succ x) (Nat.le_succ x)
    rw [pair, pair, ite_eq_right h, ite_eq_right k]
    omega

private theorem right_step (x y : Nat) : pair x y < pair x (y + 1) := by
  by_cases h : x < y
  · have k : x < y + 1 := by omega
    rw [pair, pair, ite_eq_left h, ite_eq_left k]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  · by_cases k : x < y + 1
    · have e : x = y := by omega
      subst x
      rw [pair, pair, ite_eq_right h, ite_eq_left k]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    · rw [pair, pair, ite_eq_right h, ite_eq_right k]
      omega

theorem pair_mono {x y x' y' : Nat} (h : x ≤ x') (k : y ≤ y') :
    pair x y ≤ pair x' y' := by
  suffices first : pair x y ≤ pair x' y by
    apply Nat.le_trans first
    induction k with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (right_step _ _))
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (left_step _ _))

theorem pair_lt {x y x' y' : Nat} (h : x < x') (k : y ≤ y') :
    pair x y < pair x' y' :=
  Nat.lt_of_lt_of_le (left_step x y) (pair_mono h k)

end TimeTravelZF.Coding
