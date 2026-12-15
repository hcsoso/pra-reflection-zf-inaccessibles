import TimeTravelZF.NumberOrder

/-! Existential forms of the bank and row rules, with independent
object and number shifts. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F Der
open TimeTravelZF.Aux.Union (tail)

namespace Der
variable {n m b x y : Nat} {i j : Num} {Γ : Ctx}

def openBothN {A B : F} (h : (A.conj B).exN ∈ Γ)
    (next : Der n (m+1) (A :: B :: Γ.map liftN)) : Der n m Γ := by
  apply witnessN h
  apply unpack (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right Or.inr)

def withIndex (hx : x < n) (hb : bank b ∈ Γ) (member : mem x b ∈ Γ)
    (next : Der n (m+1) (row (.var 0) x :: Γ.map liftN)) : Der n m Γ := by
  have fit : (exN (row (.var 0) x)).Fits n m := by simp [Fits, obj, num, width]; omega
  refine cut fit ?_ (bankMember (List.mem_cons_of_mem _ hb)
    (List.mem_cons_of_mem _ member) (List.mem_cons_self ..))
  apply witnessN (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))

def withLower (hi : width i ≤ m) (hy : y < n) (r : row i x ∈ Γ) (member : mem y x ∈ Γ)
    (next : Der n (m+1) (lt (.var 0) (subTerm nextVar i) :: row (.var 0) y ::
      Γ.map liftN)) : Der n m Γ := by
  have t := widthNext i hi
  have fit : (lowerRow i y).Fits n m := by
    simp only [lowerRow, Fits, obj, num, width]
    omega
  refine cut fit ?_ (rowDown hi (List.mem_cons_of_mem _ r)
    (List.mem_cons_of_mem _ member) (List.mem_cons_self ..))
  apply openBothN (A := lt (.var 0) (subTerm nextVar i)) (B := row (.var 0) y)
    (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons, List.map_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right Or.inr)

def withSupply (hb : b < n) (hi : width i ≤ m)
    (proof : Der n m ((supply i b).neg :: Γ))
    (next : Der (n+1) m (mem 0 (b+1) :: row i 0 :: Γ.map lift)) : Der n m Γ := by
  have fit : (supply i b).Fits n m := by
    simp only [supply, Fits, obj, num]
    omega
  refine cut fit ?_ proof
  apply openBoth (A := mem 0 (b+1)) (B := row i 0) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons, List.map_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right Or.inr)

def withRow (hb : b < n) (hi : width i ≤ m) (h : bank b ∈ Γ)
    (next : Der (n+1) m (mem 0 (b+1) :: row i 0 :: Γ.map lift)) : Der n m Γ :=
  withSupply hb hi (bankSupply hi (List.mem_cons_of_mem _ h) (List.mem_cons_self ..)) next

def withReply (hx : x < n) (hj : width j ≤ m) (r : row i x ∈ Γ) (h : lt j i ∈ Γ)
    (next : Der (n+1) m (mem 0 (x+1) :: row j 0 :: Γ.map lift)) : Der n m Γ :=
  withSupply hx hj (rowUp hj (List.mem_cons_of_mem _ r) (List.mem_cons_of_mem _ h)
    (List.mem_cons_self ..)) next

end Der

namespace Rows

def failure (i : Num) := ex (ex (conj (row i 1) (conj (row i 0) (sameAt 1 0).neg)))
def earlier := (exN (conj (lt (.var 0) (.var 1)) (failure (.var 0)))).neg

variable {n m x y : Nat} {i : Num} {Γ : Ctx}

theorem renameFailure (σ : Nat → Nat) (t : Num) : (failure t).rename σ = failure t := by
  have e : (sameAt 1 0).rename (ZF.up (ZF.up σ)) = sameAt 1 0 := by
    unfold sameAt
    rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]
    rfl
  simp only [failure, rename, e]
  rfl

theorem substFailure (σ : Nat → Num) (t : Num) :
    (failure t).substN σ = failure (subTerm σ t) := by
  simp only [failure, sameAt, substN, substEmbed]

theorem fitsFailure (hi : width i ≤ m) : (failure i).Fits n m := by
  have ok : (sameAt 1 0).Fits (n+2) m := fitSame (by omega) (by omega)
  simp only [failure, Fits, obj, num] at ok ⊢
  omega

def ruleOut (hx : x < n) (hy : y < n) (a : row i x ∈ Γ) (b : row i y ∈ Γ)
    (bad : (sameAt x y).neg ∈ Γ) (ok : (failure i).neg ∈ Γ) : Der n m Γ := by
  unfold failure at ok
  apply instanceAt hx ok
  have e : (sameAt 1 0).rename (ZF.up (ZF.push x id)) = sameAt (x+1) 0 := by
    unfold sameAt
    rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]
    rfl
  have f : (sameAt (x+1) 0).rename (ZF.push y id) = sameAt x y := by
    unfold sameAt
    rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]
    rfl
  simp only [inst, rename, e]
  apply instanceAt hy (List.mem_cons_self ..)
  simp only [inst, rename, f]
  apply split (A := row i x) (B := conj (row i y) (sameAt x y).neg) (List.mem_cons_self ..)
  · exact clash (A := row i x) (by simp [a]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := row i y) (by simp [b]) (List.mem_cons_self ..)
  · exact clash (A := (sameAt x y).neg) (by simp [bad]) (List.mem_cons_self ..)

end Rows
end TimeTravelZF.Aux
