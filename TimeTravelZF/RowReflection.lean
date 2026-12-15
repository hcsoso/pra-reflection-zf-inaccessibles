import TimeTravelZF.Comparable

/-! The interpreted atoms determine the arithmetic atoms on labeled
objects. A membership witness may carry a different label syntactically,
so its gap must be transferred along the equality of indices. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der
open TimeTravelZF.Aux.Union (tail)

variable {n m x y : Nat} {Γ : Ctx} {i j k : Num}

def injective (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n) (hy : y < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ) (e : sameAt x y ∈ Γ)
    (bad : (numEq i j).neg ∈ Γ) : Der n m Γ := by
  apply cut (A := lt i j) ⟨Nat.zero_le _, Nat.max_le.mpr ⟨hi,hj⟩⟩
  · exact distinct hi hx hy (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ e)
  apply cut (A := lt j i) ⟨Nat.zero_le _, Nat.max_le.mpr ⟨hj,hi⟩⟩
  · apply assertSame hy hx
    · exact sameSymm hx hy (List.mem_cons_of_mem _ (tail e)) (List.mem_cons_self ..)
    exact distinct hj hy hx (List.mem_cons_of_mem _ (tail r)) (List.mem_cons_of_mem _ (tail l))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact Compare.comparable hi hj (tail bad) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..)

def equalLabel (hi : width i ≤ m) (hx : x < n) (hy : y < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ) (e : numEq i j ∈ Γ)
    (bad : (sameAt x y).neg ∈ Γ) : Der n m Γ := by
  have fit : (row i y).Fits n m := ⟨hy, hi⟩
  refine cut fit ?_ (rowEq (List.mem_cons_of_mem _ r) (.symm (.hyp (List.mem_cons_of_mem _ e)))
    (List.mem_cons_self ..))
  exact equivalent hi hx hy (List.mem_cons_of_mem _ l) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ bad)

def moveGap (hi : width i ≤ m) (hj : width j ≤ m) (hk : width k ≤ m)
    (e : numEq i k ∈ Γ) (small : lt k j ∈ Γ) (bad : (lt i j).neg ∈ Γ) : Der n m Γ := by
  apply openGap hk hj small
  refine putGap (widthNext i hi) (widthNext j hj) (z := .var 0) (by simp [width])
    ?_ (List.mem_cons_of_mem _ (upN bad))
  exact .trans (.add (.hyp (List.mem_cons_of_mem _ (upN e))) (.refl _)) (.hyp (List.mem_cons_self ..))

def reflectOrder (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ) (yes : belongsAt x y ∈ Γ)
    (bad : (lt i j).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply withLower (x := y+1) (y := 0) hj (by omega) (upTwo r) (List.mem_cons_self ..)
  apply assertNumberEq (widthNext i hi) (j := .var 0) (by simp [width])
  · exact injective (widthNext i hi) (j := .var 0) (by simp [width])
      (x := x+1) (y := 0) (by omega) (by omega)
      (List.mem_cons_of_mem _ (upN2 (upTwo l))) (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (numberSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_self ..)
  exact moveGap (widthNext i hi) (widthNext j hj) (k := .var 0) (by simp [width])
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (upN2 (upTwo bad)))

def equalityIff (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n) (hy : y < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ)
    (bad : ((sameAt x y).iff (numEq i j)).neg ∈ Γ) : Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    exact injective hi hj hx hy (List.mem_cons_of_mem _ (tail l)) (List.mem_cons_of_mem _ (tail r))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact equalLabel hi hx hy (j := j) (List.mem_cons_of_mem _ (tail l))
      (List.mem_cons_of_mem _ (tail r)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def orderIff (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n) (hy : y < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ)
    (bad : ((belongsAt x y).iff (lt i j)).neg ∈ Γ) : Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    exact reflectOrder hi hj hx (y := y) (List.mem_cons_of_mem _ (tail l))
      (List.mem_cons_of_mem _ (tail r)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact lowerMember hi hx hy (i := j) (List.mem_cons_of_mem _ (tail l))
      (List.mem_cons_of_mem _ (tail r)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end TimeTravelZF.Aux.Rows
