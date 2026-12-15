import TimeTravelZF.Representatives

/-! Uniqueness of the empty ordinal and of the successor of a fixed
object. Both follow from agreement on interpreted members. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

def vacant (x : Nat) := all (belongsAt 0 (x+1)).neg

variable {n m x y a u : Nat} {Γ : Ctx}

theorem liftVacant (x : Nat) : (vacant x).lift = vacant (x+1) := by
  simp only [vacant, lift, all, rename, renameBelongs]
  rfl

theorem liftSuccessor (y x : Nat) :
    (successor y x).lift = successor (y+1) (x+1) := by
  simp only [successor, alternative, lift, all, F.iff, imp, rename, renameBelongs, renameSameAt]
  rfl

theorem moreSucc {B C : F} (h : successor y x ∈ Γ) :
    successor (y+1) (x+1) ∈ B :: C :: Γ.map lift := by
  rw [← liftSuccessor]
  exact upTwo h

def viaAgreement (hx : x < n) (hy : y < n) (bad : (sameAt x y).neg ∈ Γ)
    (forward : Der (n+1) m (belongsAt 0 (x+1) :: (belongsAt 0 (y+1)).neg :: Γ.map lift))
    (back : Der (n+1) m (belongsAt 0 (y+1) :: (belongsAt 0 (x+1)).neg :: Γ.map lift)) :
    Der n m Γ := by
  have fit : (agree x y).Fits n m := by
    have l : (belongsAt 0 (x+1)).Fits (n+1) m := fitBelongs (by omega) (by omega)
    have r : (belongsAt 0 (y+1)).Fits (n+1) m := fitBelongs (by omega) (by omega)
    simp only [agree, all, F.iff, imp, Fits, obj, num] at l r ⊢
    omega
  refine cut fit (sameOfAgree hx hy (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)) ?_
  apply denyAll (A := (belongsAt 0 (x+1)).iff (belongsAt 0 (y+1))) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    refine keep ?_ forward
    intro X h
    simp only [List.map_cons, List.mem_cons] at h ⊢
    exact h.imp_right (fun p => p.imp_right (fun q => Or.inr (Or.inr (Or.inr q))))
  · apply denyImp (List.mem_cons_self ..)
    refine keep ?_ back
    intro X h
    simp only [List.map_cons, List.mem_cons] at h ⊢
    exact h.imp_right (fun p => p.imp_right (fun q => Or.inr (Or.inr (Or.inr q))))

def exclude (hu : u < n) (e : vacant x ∈ Γ) (yes : belongsAt u x ∈ Γ) :
    Der n m Γ := by
  unfold vacant at e
  apply useAll hu e
  simp only [inst, rename, renameBelongs, ZF.push_zero, ZF.push_succ, id_eq]
  exact clash (List.mem_cons_of_mem _ yes) (List.mem_cons_self ..)

def rowZero (r : row .zero x ∈ Γ) (bad : (vacant x).neg ∈ Γ) : Der n m Γ := by
  unfold vacant at bad
  apply denyAll bad
  apply doubleNeg (List.mem_cons_self ..)
  apply openBelongs (i := 0) (j := x+1) (List.mem_cons_self ..)
  apply withLower (i := .zero) (x := x+2) (y := 0) (Nat.zero_le _) (by omega)
    (upTwo (upTwo r)) (List.mem_cons_self ..)
  exact noBelowZero (i := .var 0) (by simp [width]) (List.mem_cons_self ..)

def emptyUnique (hx : x < n) (hy : y < n) (l : vacant x ∈ Γ) (r : vacant y ∈ Γ)
    (bad : (sameAt x y).neg ∈ Γ) : Der n m Γ := by
  apply viaAgreement hx hy bad
  · exact exclude (u := 0) (x := x+1) (by omega) (by rw [← liftVacant]; exact upTwo l)
      (List.mem_cons_self ..)
  · exact exclude (u := 0) (x := y+1) (by omega) (by rw [← liftVacant]; exact upTwo r)
      (List.mem_cons_self ..)

def readSuccessor (hu : u < n) (h : successor y x ∈ Γ)
    (next : Der n m ((belongsAt u y).iff (alternative u x) :: Γ)) : Der n m Γ := by
  unfold successor at h
  apply useAll hu h
  simp only [alternative, inst, F.iff, imp, rename, renameBelongs, renameSameAt,
    ZF.push_zero, ZF.push_succ, id_eq]
  exact next

private def moveMember (hu : u < n) (l : successor x a ∈ Γ) (r : successor y a ∈ Γ)
    (pos : belongsAt u x ∈ Γ) (bad : (belongsAt u y).neg ∈ Γ) : Der n m Γ := by
  apply readSuccessor hu l
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  apply readSuccessor hu (tail r)
  apply useReverse (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact clash (List.mem_cons_self ..) (tail (tail bad))

def successorUnique (hx : x < n) (hy : y < n) (l : successor x a ∈ Γ) (r : successor y a ∈ Γ)
    (bad : (sameAt x y).neg ∈ Γ) : Der n m Γ := by
  apply viaAgreement hx hy bad
  · exact moveMember (u := 0) (by omega) (moreSucc l) (moreSucc r)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact moveMember (u := 0) (by omega) (moreSucc r) (moreSucc l)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end TimeTravelZF.Aux.Rows
