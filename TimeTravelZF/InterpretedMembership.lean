import TimeTravelZF.InterpretedEquality

/-! Transport of interpreted membership. A member of the left raw
representative receives a matching member of the right representative.
Only the two endpoints have to be equivalent. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F TimeTravelZF.Aux.Relation

def belongsAt (i j : Nat) :=
  embed (ZF.ObjectTranslation.atom ZF.Bisimulation.belongs i j)

namespace Der
variable {n m i j k l u : Nat} {Γ : Ctx}

theorem fitBelongs (hi : i < n) (hj : j < n) : (belongsAt i j).Fits n m :=
  embed_fits (ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.belongs_scoped hi hj) m

theorem liftBelongs (i j : Nat) : (belongsAt i j).lift = belongsAt (i+1) (j+1) := by
  unfold belongsAt lift
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.belongs_scoped]

theorem moreDenied {A B : F} (h : (belongsAt i j).neg ∈ Γ) :
    (belongsAt (i+1) (j+1)).neg ∈ A :: B :: Γ.map lift := by
  rw [← liftBelongs]
  exact upTwo h

theorem belongsBody (i j : Nat) :
    belongsAt i j = ex (conj (mem 0 (j+1)) (sameAt (i+1) 0)) := by
  unfold belongsAt
  rw [ZF.ObjectTranslation.atom, ZF.Bisimulation.belongs, ZF.Formula.rename,
    ZF.Formula.rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]
  rfl

def openBelongs (h : belongsAt i j ∈ Γ)
    (next : Der (n+1) m (mem 0 (j+1) :: sameAt (i+1) 0 :: Γ.map lift)) : Der n m Γ := by
  rw [belongsBody] at h
  exact openBoth h next

def denyBelongs (hu : u < n) (h : (belongsAt i j).neg ∈ Γ) (member : mem u j ∈ Γ)
    (next : Der n m ((sameAt i u).neg :: Γ)) : Der n m Γ := by
  rw [belongsBody] at h
  apply instanceAt hu h
  have e : (sameAt (i+1) 0).rename (ZF.push u id) = sameAt i u := by
    unfold sameAt
    rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]
    rfl
  simp only [inst, rename, e, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := mem u j) (by simp [member]) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · simp [old]

def rawBelongs (hi : i < n) (h : mem i j ∈ Γ) (bad : (belongsAt i j).neg ∈ Γ) :
    Der n m Γ :=
  denyBelongs hi bad h (sameRefl hi (List.mem_cons_self ..))

def transportRight (hi : i < n) (hj : j < n) (hl : l < n)
    (eq : sameAt j l ∈ Γ) (pos : belongsAt i j ∈ Γ) (bad : (belongsAt i l).neg ∈ Γ) :
    Der n m Γ := by
  apply openBelongs pos
  apply openSame (x := j+1) (y := l+1) (moreSame eq)
  apply replyLeft (x := j+2) (y := l+2) (u := 1) (f := 0) (by omega) (by omega) (by omega)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (upTwo (List.mem_cons_self ..))
  apply denyBelongs (i := i+3) (j := l+3) (Nat.succ_pos _)
    (moreDenied (moreDenied (moreDenied bad))) (List.mem_cons_self ..)
  apply assertSame (a := 2) (b := 0) (by omega) (by omega)
  · exact useSame (f := 1) (x := 2) (y := 0) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (upTwo (List.mem_cons_self ..))))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)
  · exact sameTrans (a := i+3) (b := 2) (c := 0) (by omega) (by omega) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (moreSame (moreSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def transportLeft (hi : i < n) (hk : k < n) (eq : sameAt k i ∈ Γ)
    (pos : belongsAt i j ∈ Γ) (bad : (belongsAt k j).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs pos
  apply denyBelongs (i := k+1) (j := j+1) (Nat.succ_pos _) (moreDenied bad) (List.mem_cons_self ..)
  exact sameTrans (a := k+1) (b := i+1) (c := 0) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (moreSame eq))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_self ..)

def belongsCongr (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (left : sameAt k i ∈ Γ) (right : sameAt j l ∈ Γ)
    (pos : belongsAt i j ∈ Γ) (bad : (belongsAt k l).neg ∈ Γ) : Der n m Γ := by
  apply cut (fitBelongs hk hj)
  · exact transportRight hk hj hl (List.mem_cons_of_mem _ right)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)
  · exact transportLeft hi hk (List.mem_cons_of_mem _ left)
      (List.mem_cons_of_mem _ pos) (List.mem_cons_self ..)

def sameCongr (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (left : sameAt k i ∈ Γ) (right : sameAt j l ∈ Γ)
    (pos : sameAt i j ∈ Γ) (bad : (sameAt k l).neg ∈ Γ) : Der n m Γ := by
  apply assertSame hk hj
  · exact sameTrans hk hi hj (List.mem_cons_of_mem _ left)
      (List.mem_cons_of_mem _ pos) (List.mem_cons_self ..)
  · exact sameTrans hk hj hl (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ right) (List.mem_cons_of_mem _ bad)

end Der
end TimeTravelZF.Aux
