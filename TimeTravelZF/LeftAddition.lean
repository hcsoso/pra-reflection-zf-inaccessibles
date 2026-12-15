import TimeTravelZF.MixedInduction

/-! Addition recurses on the second input. To compare two successors
we also need the successor rule for the first input. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Der
open F
open TimeTravelZF.Aux.Union (tail)

variable {n m : Nat} {Γ : Ctx} {i j p t : Num}

def assertNumberEq (hi : width i ≤ m) (hj : width j ≤ m)
    (prove : Der n m ((numEq i j).neg :: Γ))
    (next : Der n m (numEq i j :: Γ)) : Der n m Γ :=
  cut (A := numEq i j) ⟨Nat.zero_le _, Nat.max_le.mpr ⟨hi,hj⟩⟩ next prove

def zeroAdd (ht : width t ≤ m) (bad : (numEq (.add .zero t) t).neg ∈ Γ) : Der n m Γ := by
  let P := (numEq (.add .zero (.var 0)) (.var 0)).neg
  apply byMinimum (P := P) (by simp [P, Fits, obj, num, width]) ht bad
  · intro Δ e no
    exact calculate (((Calculation.add (.refl .zero) (.hyp e)).trans (.addZero .zero)).trans
      (.symm (.hyp e))) no
  · intro Δ e no ih
    apply doubleNeg (A := numEq (.add .zero (.var 0)) (.var 0)) ih
    have z := Calculation.hyp (List.mem_cons_of_mem (numEq (.add .zero (.var 0)) (.var 0)) e)
    exact calculate ((((Calculation.add (.refl .zero) z).trans (.addSucc .zero (.var 0))).trans
      (.succ (.hyp (List.mem_cons_self ..)))).trans z.symm) (List.mem_cons_of_mem _ no)

def succAdd (hp : width p ≤ m) (ht : width t ≤ m)
    (bad : (numEq (.add (.succ p) t) (.succ (.add p t))).neg ∈ Γ) : Der n m Γ := by
  let q := subTerm nextVar p
  let P := (numEq (.add (.succ q) (.var 0)) (.succ (.add q (.var 0)))).neg
  have hq : width q ≤ m+1 := widthNext p hp
  have h : P.instN t ∈ Γ := by
    simp only [P, q, instN, substN, subTerm, reopenTerm, ZF.push_zero]
    exact bad
  apply byMinimum (P := P) (by simp [P, Fits, obj, num, width, Nat.max_le, hq]) ht h
  · intro Δ e no
    have z := Calculation.hyp e
    exact calculate (((Calculation.add (.refl (.succ q)) z).trans (.addZero _)).trans
      (.succ (((Calculation.add (.refl q) z).trans (.addZero _)).symm))) no
  · intro Δ e no ih
    let r := subTerm nextVar q
    have prev : (numEq (.add (.succ r) (.var 0)) (.succ (.add r (.var 0)))).neg.neg ∈ Δ := by
      simp only [P, q, substN, subTerm, under_shift] at ih
      exact ih
    apply doubleNeg prev
    have z := Calculation.hyp (List.mem_cons_of_mem
      (numEq (.add (.succ r) (.var 0)) (.succ (.add r (.var 0)))) e)
    exact calculate ((((Calculation.add (.refl (.succ r)) z).trans (.addSucc _ _)).trans
      (.succ (.hyp (List.mem_cons_self ..)))).trans
      (.succ (((Calculation.add (.refl r) z).trans (.addSucc _ _)).symm)))
      (List.mem_cons_of_mem _ no)

end TimeTravelZF.Aux.Der
