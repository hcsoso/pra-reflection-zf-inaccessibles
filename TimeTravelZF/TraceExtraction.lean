import TimeTravelZF.TraceBounds

/-! No first missing correct entry can occur before or at the endpoint.
In the successor case the preceding index is strictly below the endpoint,
so the transition clause applies to the preceding witness. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace.Op
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f x y z : Nat} {Γ : Ctx} {p i j k : Num} {o : Op}

def advanceLocated (read : o.ReadUpdate) (hp : width p ≤ m) (hi : width i ≤ m)
    (hj : width j ≤ m) (hk : width k ≤ m) (hx : x < n) (hy : y < n)
    (e : numEq i (.succ k) ∈ Γ) (small : lt k j ∈ Γ)
    (a : represents p x ∈ Γ) (b : represents j y ∈ Γ) (stepsAt : o.steps f x y ∈ Γ)
    (found : located f k (o.result p k) ∈ Γ) (bad : (located f i (o.result p i)).neg ∈ Γ) :
    Der n m Γ := by
  unfold located at found
  apply openThree found
  have arg := upMem (upMem a)
  have endAt := upMem (upMem b)
  have s := upMem (upMem stepsAt)
  have deny := upMem (upMem bad)
  simp only [lift, rename, renameRep, renSteps, renLocated] at arg endAt s deny
  apply assertBelongs (i := 1) (j := y+2) (by omega) (by omega)
  · exact membershipOfLt hk hj (r := 1) (y := y+2) (by omega) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail endAt))
      (tail (tail (upMem (upMem small)))) (List.mem_cons_self ..)
  apply readStep (i := 1) (v := 0) (by omega) (by omega) (tail (tail s))
    (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
  exact nextLocated read hp hi hk (x := x+2) (r := 1) (w := 0) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e)))))
    (List.mem_cons_of_mem _ (tail (tail arg))) (tail (List.mem_cons_self ..))
    (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (tail (tail deny)))

def openPremises (h : o.premises f x y p j ∈ Γ)
    (next : Der n m (represents p x :: represents j y :: o.base f x :: o.steps f x y :: Γ)) :
    Der n m Γ := by
  unfold premises at h
  apply unpack h
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X a
  simp only [List.mem_cons] at a ⊢
  rcases a with rfl | rfl | rfl | rfl | old <;> simp_all only [eq_self, or_true, true_or]

def noZero (hp : width p ≤ m) (hi : width i ≤ m) (hx : x < n)
    (e : numEq i .zero ∈ Γ) (h : o.shortfall f x y p j i ∈ Γ) : Der n m Γ := by
  unfold shortfall at h
  apply unpack h
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply openPremises (tail (List.mem_cons_self ..))
  exact firstLocated (o := o) (f := f) hp hi hx (by simp [e]) (List.mem_cons_self ..)
    (tail (List.mem_cons_self ..)) (by simp)

def noSuccessor (read : o.ReadUpdate) (hp : width p ≤ m) (hi : width i ≤ m)
    (hj : width j ≤ m) (hk : width k ≤ m) (hx : x < n) (hy : y < n)
    (e : numEq i (.succ k) ∈ Γ) (h : o.shortfall f x y p j i ∈ Γ)
    (ih : (o.shortfall f x y p j k).neg ∈ Γ) : Der n m Γ := by
  unfold shortfall at h
  apply unpack h
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine cut (A := lt k j) ⟨Nat.zero_le _,Nat.max_le.mpr ⟨hk,hj⟩⟩ ?_
    (beforeEnd hi hj hk (List.mem_cons_of_mem _ (tail (tail e)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
  apply atEarlier (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (tail (tail ih)))
  apply openPremises (tail (tail (List.mem_cons_self ..)))
  exact advanceLocated read hp hi hj hk hx hy (f := f) (by simp [e]) (by simp)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (tail (tail (List.mem_cons_self ..)))
    (by simp)

def findLast (read : o.ReadUpdate) (hp : width p ≤ m) (hj : width j ≤ m)
    (hf : f < n) (hx : x < n) (hy : y < n) (a : represents p x ∈ Γ) (b : represents j y ∈ Γ)
    (l : o.base f x ∈ Γ) (s : o.steps f x y ∈ Γ)
    (bad : (located f j (o.result p j)).neg ∈ Γ) : Der n m Γ := by
  refine cut (o.fitShortfall hf hx hy hp hj hj) ?_ (atLimit (List.mem_cons_of_mem _ a)
    (List.mem_cons_of_mem _ b) (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ s)
    (List.mem_cons_of_mem _ bad) (List.mem_cons_self ..))
  let P := subTerm nextVar p
  let J := subTerm nextVar j
  have hP := widthNext p hp
  have hJ := widthNext j hj
  apply byMinimum (P := o.shortfall f x y P J (.var 0))
    (o.fitShortfall hf hx hy hP hJ (by simp [width])) hj
  · simp only [P, J, instN, subShortfall, reopenTerm, subTerm, ZF.push_zero]
    exact List.mem_cons_self ..
  · intro Δ e h
    exact noZero hP (by simp [width]) hx e h
  · intro Δ e h ih
    rw [liftN, subShortfall] at h
    simp only [P, J, subShortfall, under_shift] at ih
    exact noSuccessor read (widthNext P hP) (by simp [width]) (widthNext J hJ)
      (by simp [width]) hx hy e h ih

def readBody (read : o.ReadUpdate) (hp : width p ≤ m) (hj : width j ≤ m)
    (hf : f < n) (hx : x < n) (hy : y < n) (hz : z < n)
    (a : represents p x ∈ Γ) (b : represents j y ∈ Γ) (h : o.body f x y z ∈ Γ)
    (bad : (represents (o.result p j) z).neg ∈ Γ) : Der n m Γ := by
  unfold body at h
  apply unpack h
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine cut (fitLocated hf hj (o.fitsResult hp hj)) ?_ ?_
  · exact endpoint hf hy hz hj (q := o.result p j) (by simp) (by simp [b])
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..) (by simp [bad])
  · exact findLast read hp hj hf hx hy (by simp [a]) (by simp [b])
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
      (List.mem_cons_self ..)

def extractTrace (read : o.ReadUpdate) : o.Extract := by
  intro n m x y z p j Γ hp hj hx hy hz a b h bad
  rw [expansion] at h
  apply witness h
  exact readBody read hp hj (f := 0) (x := x+1) (y := y+1) (z := z+1)
    (by omega) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (by rw [← liftRep]; exact upMem a))
    (List.mem_cons_of_mem _ (by rw [← liftRep]; exact upMem b))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (shiftDeny (liftRep ..) bad))

def extractAddition : Extract .plus := extractTrace plusUpdate

def extractMultiplication : Extract .times := extractTrace (timesUpdate extractAddition)

end TimeTravelZF.Aux.Trace.Op
