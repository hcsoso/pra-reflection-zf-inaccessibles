import TimeTravelZF.RowSuccessor

/-! A member x of the interpreted bank has a representative a carrying
a row label. The label need never be assigned to x itself. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

def alternative (u x : Nat) := (conj (belongsAt u x).neg (sameAt u x).neg).neg
def successor (b x : Nat) :=
  all ((belongsAt 0 (b+1)).iff (alternative 0 (x+1)))

variable {n m u a b x : Nat} {i : Num} {Γ : Ctx}

private def forth (hi : width i ≤ m) (hu : u < n) (ha : a < n) (hx : x < n)
    (left : row i a ∈ Γ) (right : row (.succ i) b ∈ Γ) (eq : sameAt x a ∈ Γ)
    (yes : belongsAt u b ∈ Γ) (bad : (alternative u x).neg ∈ Γ) : Der n m Γ := by
  apply doubleNeg bad
  apply unpack (List.mem_cons_self ..)
  apply assertSame ha hx
  · exact sameSymm hx ha (tail (tail eq)) (List.mem_cons_self ..)
  apply cut (fitSame hu ha)
  · exact sameTrans hu ha hx (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  apply cut (fitBelongs hu ha)
  · exact transportRight hu ha hx (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  · exact descend hi hu ha (tail (tail (tail left))) (tail (tail (tail right)))
      (tail (tail (tail yes))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

private def back (hi : width i ≤ m) (hu : u < n) (ha : a < n) (hb : b < n) (hx : x < n)
    (left : row i a ∈ Γ) (right : row (.succ i) b ∈ Γ) (eq : sameAt x a ∈ Γ)
    (yes : alternative u x ∈ Γ) (bad : (belongsAt u b).neg ∈ Γ) : Der n m Γ := by
  apply casesOr (A := belongsAt u x) (B := sameAt u x) yes
  · apply assertBelongs hu ha
    · exact transportRight hu hx ha (tail eq) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_self ..)
    · exact grow hi hu hb (tail left) (tail right) (List.mem_cons_self ..) (tail bad)
  · apply assertSame hu ha
    · exact sameTrans hu hx ha (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (tail eq) (List.mem_cons_self ..)
    apply assertBelongs ha hb
    · exact previous hi ha hb (List.mem_cons_of_mem _ (tail left))
        (List.mem_cons_of_mem _ (tail right)) (List.mem_cons_self ..)
    · exact transportLeft ha hu (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail bad))

def successorLaw (hi : width i ≤ m) (ha : a < n) (hb : b < n) (hx : x < n)
    (left : row i a ∈ Γ) (right : row (.succ i) b ∈ Γ) (eq : sameAt x a ∈ Γ)
    (bad : (successor b x).neg ∈ Γ) : Der n m Γ := by
  unfold successor at bad
  apply denyAll bad
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact forth (u := 0) (a := a+1) (b := b+1) (x := x+1) hi (by omega) (by omega) (by omega)
      (tail (upTwo left)) (tail (upTwo right)) (tail (moreSame eq))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact back (u := 0) (a := a+1) (b := b+1) (x := x+1) hi (by omega) (by omega)
      (by omega) (by omega) (tail (upTwo left)) (tail (upTwo right)) (tail (moreSame eq))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def containsEmpty (b : Nat) := ex (conj (belongsAt 0 (b+1)) (all (belongsAt 0 1).neg))

def empty (hb : b < n) (banked : bank b ∈ Γ) (bad : (containsEmpty b).neg ∈ Γ) :
    Der n m Γ := by
  apply withRow hb (i := .zero) (Nat.zero_le _) banked
  have e : (containsEmpty b).neg.lift = (containsEmpty (b+1)).neg := by
    simp only [containsEmpty, lift, all, rename, renameBelongs]
    rfl
  have deny := upMem bad
  rw [e] at deny
  unfold containsEmpty at deny
  apply instanceAt (Nat.succ_pos _) (tail deny)
  have f : (conj (belongsAt 0 (b+2)) (all (belongsAt 0 1).neg)).inst 0 =
      conj (belongsAt 0 (b+1)) (all (belongsAt 0 1).neg) := by
    simp only [inst, all, rename, renameBelongs]
    rfl
  rw [f]
  apply split (List.mem_cons_self ..)
  · exact rawBelongs (i := 0) (j := b+1) (by omega) (tail (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  apply denyAll (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  apply openBelongs (i := 0) (j := 1) (List.mem_cons_self ..)
  apply withLower (i := .zero) (x := 2) (y := 0) (Nat.zero_le _) (by omega)
    (upTwo (upTwo (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))))
    (List.mem_cons_self ..)
  exact noBelowZero (i := .var 0) (by simp [width]) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Rows
