import TimeTravelZF.RowEquivalence

/-! The members of a successor row are precisely the members of the
previous row together with that row's equivalence class. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der
open TimeTravelZF.Aux.Union (tail)

variable {n m u z a b : Nat} {i j : Num} {Γ : Ctx}

def lowerMember (hj : width j ≤ m) (hz : z < n) (hb : b < n)
    (low : row j z ∈ Γ) (high : row i b ∈ Γ) (below : lt j i ∈ Γ)
    (bad : (belongsAt z b).neg ∈ Γ) : Der n m Γ := by
  apply withReply hb hj high below
  apply denyBelongs (i := z+1) (j := b+1) (u := 0) (by omega)
    (moreDenied bad) (List.mem_cons_self ..)
  exact equivalent (x := z+1) (y := 0) hj (by omega) (by omega)
    (List.mem_cons_of_mem _ (upTwo low)) (tail (List.mem_cons_self ..))
    (List.mem_cons_self ..)

private def viaLower (hj : width j ≤ m) (hz : z < n) (hb : b < n) (hu : u < n)
    (low : row j z ∈ Γ) (high : row i b ∈ Γ) (below : lt j i ∈ Γ)
    (eq : sameAt u z ∈ Γ) (bad : (belongsAt u b).neg ∈ Γ) : Der n m Γ := by
  apply assertBelongs hz hb
  · exact lowerMember hj hz hb (List.mem_cons_of_mem _ low) (List.mem_cons_of_mem _ high)
      (List.mem_cons_of_mem _ below) (List.mem_cons_self ..)
  exact transportLeft hz hu (List.mem_cons_of_mem _ eq) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ bad)

def previous (hi : width i ≤ m) (ha : a < n) (hb : b < n)
    (left : row i a ∈ Γ) (right : row (.succ i) b ∈ Γ)
    (bad : (belongsAt a b).neg ∈ Γ) : Der n m Γ := by
  have fit : (lt i (.succ i)).Fits n m := by simp [Fits, obj, num, width, hi]
  refine cut fit ?_ (belowNext hi (List.mem_cons_self ..))
  exact lowerMember hi ha hb (List.mem_cons_of_mem _ left) (List.mem_cons_of_mem _ right)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)

def grow (hi : width i ≤ m) (hu : u < n) (hb : b < n)
    (left : row i a ∈ Γ) (right : row (.succ i) b ∈ Γ) (yes : belongsAt u a ∈ Γ)
    (bad : (belongsAt u b).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply withLower (i := i) (x := a+1) (y := 0) hi (by omega)
    (upTwo left) (List.mem_cons_self ..)
  have fit : (lt (.var 0) (.succ (subTerm nextVar i))).Fits (n+1) (m+1) := by
    simp [Fits, obj, num, width, Nat.max_le, widthNext i hi]
  refine cut fit ?_ (belowStep (widthNext i hi) (j := .var 0) (by simp [width])
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
  exact viaLower (i := .succ (subTerm nextVar i)) (j := .var 0)
    (z := 0) (b := b+1) (u := u+1) (by simp [width]) (by omega) (by omega) (by omega)
    (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (upN2 (upTwo right)))
    (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (numberSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (List.mem_cons_of_mem _ (numberDenied (moreDenied bad)))

private def classify (hi : width i ≤ m) (hj : width j ≤ m)
    (hu : u < n) (ha : a < n) (hz : z < n)
    (left : row i a ∈ Γ) (low : row j z ∈ Γ) (small : lt j (.succ i) ∈ Γ)
    (eq : sameAt u z ∈ Γ) (bad : (belongsAt u a).neg ∈ Γ)
    (diff : (sameAt u a).neg ∈ Γ) : Der n m Γ := by
  have fit : (numEq j i).Fits n m := by simp [Fits, obj, num, Nat.max_le, hi, hj]
  apply cut fit
  · have ok : (row i z).Fits n m := by simp [Fits, obj, num, hi]; omega
    refine cut ok ?_ (rowEq (tail low) (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_self ..))
    apply assertSame hz ha
    · exact equivalent hi hz ha (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_of_mem _ (tail left)) (List.mem_cons_self ..)
    exact sameTrans hu hz ha (List.mem_cons_of_mem _ (tail eq)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (tail diff))
  · have ok : (lt j i).Fits n m := by simp [Fits, obj, num, Nat.max_le, hi, hj]
    refine cut ok ?_ (splitNext hi hj (tail small) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..))
    exact viaLower hj hz ha hu (tail low) (tail left) (List.mem_cons_self ..)
      (tail eq) (tail bad)

def descend (hi : width i ≤ m) (hu : u < n) (ha : a < n)
    (left : row i a ∈ Γ) (right : row (.succ i) b ∈ Γ) (yes : belongsAt u b ∈ Γ)
    (bad : (belongsAt u a).neg ∈ Γ) (diff : (sameAt u a).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply withLower (i := .succ i) (x := b+1) (y := 0) hi (by omega)
    (upTwo right) (List.mem_cons_self ..)
  have shifted := upN (moreNotSame (A := mem 0 (b+1)) (B := sameAt (u+1) 0) diff)
  have e : (sameAt (u+1) (a+1)).neg.liftN = (sameAt (u+1) (a+1)).neg :=
    congrArg F.neg (substEmbed _ _)
  rw [e] at shifted
  exact classify (u := u+1) (a := a+1) (z := 0) (widthNext i hi) (j := .var 0)
    (by simp [width]) (by omega) (by omega) (by omega) (upN2 (upTwo left))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (numberSame (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (numberDenied (moreDenied bad)) (tail shifted)

end TimeTravelZF.Aux.Rows
