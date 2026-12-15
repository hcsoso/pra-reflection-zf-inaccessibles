import TimeTravelZF.LeftAddition

/-! A least index incomparable with some other index cannot be zero.
When both are successors, compare their predecessors and lift the answer. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Compare
open Der F
open TimeTravelZF.Aux.Union (tail)

def apart (i j : Num) :=
  conj (numEq i j).neg (conj (lt i j).neg (lt j i).neg)

def fails (i : Num) := exN (apart (subTerm nextVar i) (.var 0))

variable {n m : Nat} {Γ : Ctx} {i j u v : Num}

def zeroSucc (hi : width i ≤ m) (hj : width j ≤ m) (hv : width v ≤ m)
    (l : numEq i .zero ∈ Γ) (r : numEq j (.succ v) ∈ Γ)
    (bad : (lt i j).neg ∈ Γ) : Der n m Γ := by
  apply assertNumberEq (i := .add .zero (.succ v)) (j := .succ v)
    (by simp [width, hv]) hv
  · exact zeroAdd (t := .succ v) hv (List.mem_cons_self ..)
  exact putGap hi hj hv
    (((Calculation.add (.hyp (List.mem_cons_of_mem _ l)) (.refl _)).trans
      (.hyp (List.mem_cons_self ..))).trans (.symm (.hyp (List.mem_cons_of_mem _ r))))
    (List.mem_cons_of_mem _ bad)

def raiseGap (hi : width i ≤ m) (hj : width j ≤ m) (hu : width u ≤ m) (hv : width v ≤ m)
    (l : numEq i (.succ u) ∈ Γ) (r : numEq j (.succ v) ∈ Γ)
    (small : lt u v ∈ Γ) (bad : (lt i j).neg ∈ Γ) : Der n m Γ := by
  apply openGap hu hv small
  let a := subTerm nextVar u
  have ha : width a ≤ m+1 := widthNext u hu
  apply assertNumberEq (i := .add (.succ a) (.succ (.var 0))) (j := .succ (.add a (.succ (.var 0))))
    (by simp [width, Nat.max_le, ha]) (by simp [width, Nat.max_le, ha])
  · exact succAdd ha (t := .succ (.var 0)) (by simp [width]) (List.mem_cons_self ..)
  refine putGap (widthNext i hi) (widthNext j hj) (z := .var 0)
    (by simp [width]) ?_ (upN2 bad)
  exact (((Calculation.add (.hyp (upN2 l)) (.refl _)).trans (.hyp (List.mem_cons_self ..))).trans
    (.succ (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))))).trans (.symm (.hyp (upN2 r)))

private def zeros (l : numEq i .zero ∈ Γ) (r : numEq j .zero ∈ Γ)
    (bad : (numEq i j).neg ∈ Γ) : Der n m Γ :=
  calculate ((Calculation.hyp l).trans (.symm (.hyp r))) bad

private def base (l : numEq (.var 0) .zero ∈ Γ) (h : fails (.var 0) ∈ Γ) :
    Der n (m+1) Γ := by
  unfold fails at h
  apply witnessN h
  apply unpack (A := (numEq (.var 1) (.var 0)).neg)
    (B := conj (lt (.var 1) (.var 0)).neg (lt (.var 0) (.var 1)).neg) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply byPred (t := .var 0) (by simp [width])
  · exact zeros (i := .var 1) (j := .var 0) (tail (tail (tail (upN l))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  · exact zeroSucc (i := .var 2) (j := .var 1) (v := .var 0)
      (by simp [width]) (by simp [width]) (by simp [width])
      (List.mem_cons_of_mem _ (upN (List.mem_cons_of_mem _ (tail (tail (upN l))))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (upN (List.mem_cons_self ..)))

private def both (l : numEq (.var 3) (.succ (.var 2)) ∈ Γ)
    (r : numEq (.var 1) (.succ (.var 0)) ∈ Γ)
    (no : (numEq (.var 3) (.var 1)).neg ∈ Γ)
    (less : (lt (.var 3) (.var 1)).neg ∈ Γ) (more : (lt (.var 1) (.var 3)).neg ∈ Γ)
    (ih : (fails (.var 2)).neg ∈ Γ) : Der n (m+4) Γ := by
  unfold fails at ih
  apply instanceN (t := .var 0) (by simp [width]) ih
  apply split (A := (numEq (.var 2) (.var 0)).neg)
    (B := conj (lt (.var 2) (.var 0)).neg (lt (.var 0) (.var 2)).neg) (List.mem_cons_self ..)
  · apply doubleNeg (List.mem_cons_self ..)
    exact calculate (((Calculation.hyp (List.mem_cons_of_mem _ (tail l))).trans
      (.succ (.hyp (List.mem_cons_self ..)))).trans
      (.symm (.hyp (List.mem_cons_of_mem _ (tail r))))) (List.mem_cons_of_mem _ (tail no))
  apply split (List.mem_cons_self ..)
  · apply doubleNeg (List.mem_cons_self ..)
    exact raiseGap (i := .var 3) (j := .var 1) (u := .var 2) (v := .var 0)
      (by simp [width]) (by simp [width]) (by simp [width]) (by simp [width])
      (tail (tail l)) (tail (tail r)) (List.mem_cons_self ..) (tail (tail less))
  · apply doubleNeg (List.mem_cons_self ..)
    exact raiseGap (i := .var 1) (j := .var 3) (u := .var 0) (v := .var 2)
      (by simp [width]) (by simp [width]) (by simp [width]) (by simp [width])
      (tail (tail r)) (tail (tail l)) (List.mem_cons_self ..) (tail (tail more))

private def step (l : numEq (.var 1) (.succ (.var 0)) ∈ Γ) (h : fails (.var 1) ∈ Γ)
    (ih : (fails (.var 0)).neg ∈ Γ) : Der n (m+2) Γ := by
  unfold fails at h
  apply witnessN h
  apply unpack (A := (numEq (.var 2) (.var 0)).neg)
    (B := conj (lt (.var 2) (.var 0)).neg (lt (.var 0) (.var 2)).neg) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply byPred (t := .var 0) (by simp [width])
  · exact zeroSucc (i := .var 0) (j := .var 2) (v := .var 1)
      (by simp [width]) (by simp [width]) (by simp [width])
      (List.mem_cons_self ..) (tail (tail (tail (upN l)))) (tail (List.mem_cons_self ..))
  · exact both
      (List.mem_cons_of_mem _ (upN (List.mem_cons_of_mem _ (tail (tail (upN l))))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (upN (tail (List.mem_cons_self ..))))
      (List.mem_cons_of_mem _ (upN (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (upN (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_of_mem _ (upN (List.mem_cons_of_mem _ (tail (tail (upN ih))))))

def comparable (hi : width i ≤ m) (hj : width j ≤ m)
    (neq : (numEq i j).neg ∈ Γ) (less : (lt i j).neg ∈ Γ) (more : (lt j i).neg ∈ Γ) :
    Der n m Γ := by
  have fit : (fails i).Fits n m := by
    have w := widthNext _ hi
    simp only [fails, apart, Fits, obj, num, width]
    omega
  apply cut fit
  · have e : (fails (.var 0)).instN i = fails i := by
      simp only [fails, apart, instN, substN, subTerm, nextVar, under, ZF.push_zero, ZF.push_succ]
      rfl
    apply byMinimum (P := fails (.var 0)) (t := i)
      (by simp [fails, apart, Fits, obj, num, width, subTerm, nextVar]) hi
    · rw [e]; exact List.mem_cons_self ..
    · exact fun l h => base l h
    · exact fun l h ih => step l h ih
  · apply instanceN (A := apart (subTerm nextVar i) (.var 0)) hj (List.mem_cons_self ..)
    simp only [apart, instN, substN, subTerm, reopenTerm, ZF.push_zero]
    apply split (List.mem_cons_self ..)
    · exact clash (A := (numEq i j).neg) (by simp [neq]) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (A := (lt i j).neg) (by simp [less]) (List.mem_cons_self ..)
    · exact clash (A := (lt j i).neg) (by simp [more]) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Compare
