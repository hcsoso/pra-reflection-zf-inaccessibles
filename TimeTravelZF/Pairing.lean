import Std

set_option autoImplicit false

/-! Square pairing codes two natural numbers by the interval between consecutive
squares indexed by the larger coordinate. A bounded search locates this interval
when decoding. Adding one to a pair code reserves zero for an empty tree. -/

namespace TimeTravelZF.Coding

/-- Each interval from `k * k` to `(k + 1) * (k + 1) - 1` codes the pairs
whose larger coordinate is `k`. -/
def pair (x y : Nat) : Nat :=
  if x < y then y * y + x else x * x + x + y

/-- Search the candidates from `limit` down to zero for a square at most `n`. -/
private def rootUpTo (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else rootUpTo n k

private def root (n : Nat) : Nat := rootUpTo n n

private theorem rootUpTo_square_le (n limit : Nat) :
    rootUpTo n limit * rootUpTo n limit ≤ n := by
  induction limit with
  | zero => exact Nat.zero_le n
  | succ k ih =>
    rw [rootUpTo]
    split
    · assumption
    · exact ih

private theorem le_rootUpTo {k n limit : Nat} (within : k ≤ limit) (fits : k * k ≤ n) :
    k ≤ rootUpTo n limit := by
  induction limit with
  | zero => exact within
  | succ l ih =>
    rw [rootUpTo]
    split
    · exact within
    · rename_i tooLarge
      have different : k ≠ l + 1 := fun h ↦ tooLarge (h ▸ fits)
      exact ih (by omega)

private theorem root_lt_next_square (n : Nat) : n < (root n + 1) * (root n + 1) := by
  by_cases h : (root n + 1) * (root n + 1) ≤ n
  · have within : root n + 1 ≤ n := Nat.le_trans (Nat.le_mul_self _) h
    have impossible : root n + 1 ≤ root n := le_rootUpTo within h
    omega
  · omega

private theorem root_eq_of_interval {n k : Nat} (lower : k * k ≤ n)
    (upper : n < (k + 1) * (k + 1)) : root n = k := by
  apply Nat.le_antisymm
  · by_cases h : k < root n
    · have ltRoot : k + 1 ≤ root n := Nat.succ_le_iff.mpr h
      have ltSquare := Nat.mul_le_mul ltRoot ltRoot
      have rootFits : root n * root n ≤ n := rootUpTo_square_le n n
      omega
    · omega
  · exact le_rootUpTo (Nat.le_trans (Nat.le_mul_self _) lower) lower

private theorem next_square (k : Nat) : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- Decode the larger coordinate from the containing interval, then read its
position and the other coordinate from the offset. -/
def unpair (n : Nat) : Nat × Nat :=
  let k := root n
  let d := n - k * k
  if d < k then (d, k) else (k, d - k)

@[simp] theorem unpair_pair (x y : Nat) : unpair (pair x y) = (x, y) := by
  by_cases xy : x < y
  · rw [pair, ite_eq_left xy]
    have square : root (y * y + x) = y := by
      apply root_eq_of_interval
      · omega
      · rw [next_square]
        omega
    have offset : y * y + x - y * y = x := by omega
    simp [unpair, square, offset, xy]
  · rw [pair, ite_eq_right xy]
    have square : root (x * x + x + y) = x := by
      apply root_eq_of_interval
      · omega
      · rw [next_square]
        omega
    have offset : x * x + x + y - x * x = x + y := by omega
    have notBelow : ¬ x + y < x := by omega
    simp [unpair, square, offset, notBelow]

@[simp] theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  let k := root n
  let d := n - k * k
  have lower : k * k ≤ n := rootUpTo_square_le n n
  have upper : n < (k + 1) * (k + 1) := root_lt_next_square n
  rw [next_square] at upper
  change pair (if d < k then (d, k) else (k, d - k)).1
    (if d < k then (d, k) else (k, d - k)).2 = n
  by_cases h : d < k
  · simp only [ite_eq_left h, pair]
    dsimp [d]
    omega
  · have other : ¬ k < d - k := by
      dsimp [d]
      omega
    simp only [ite_eq_right h, pair, ite_eq_right other]
    dsimp [d] at h ⊢
    omega

theorem left_le_pair (x y : Nat) : x ≤ pair x y := by
  unfold pair
  split <;> omega

theorem right_le_pair (x y : Nat) : y ≤ pair x y := by
  have square := Nat.le_mul_self y
  unfold pair
  split <;> omega

theorem unpair_fst_le (n : Nat) : (unpair n).1 ≤ n := by
  simpa only [pair_unpair] using left_le_pair (unpair n).1 (unpair n).2

theorem unpair_snd_le (n : Nat) : (unpair n).2 ≤ n := by
  simpa only [pair_unpair] using right_le_pair (unpair n).1 (unpair n).2

/-- Code of an empty tree. -/
def nil : Nat := 0

/-- Code a tree node with two given fields. -/
def node (x y : Nat) : Nat := pair x y + 1

@[simp] theorem node_ne_nil (x y : Nat) : node x y ≠ nil :=
  Nat.succ_ne_zero _

theorem left_lt_node (x y : Nat) : x < node x y :=
  Nat.lt_succ_of_le (left_le_pair x y)

theorem right_lt_node (x y : Nat) : y < node x y :=
  Nat.lt_succ_of_le (right_le_pair x y)

end TimeTravelZF.Coding
