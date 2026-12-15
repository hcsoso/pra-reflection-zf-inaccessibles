import TimeTravelZF.RowReflection

/-! A representative need only be equivalent to a labeled row. Changing
either object to that row preserves each interpreted atomic test. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der
open TimeTravelZF.Aux.Union (tail)

def represents (i : Num) (x : Nat) := ex (conj (row i 0) (sameAt (x+1) 0))

variable {n m x y u v : Nat} {Γ : Ctx} {i j : Num}

theorem renameSameAt (σ : Nat → Nat) (x y : Nat) :
    (sameAt x y).rename σ = sameAt (σ x) (σ y) := by
  unfold sameAt
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]

theorem renameRep (σ : Nat → Nat) (i : Num) (x : Nat) :
    (represents i x).rename σ = represents i (σ x) := by
  simp only [represents, rename, renameSameAt]
  rfl

theorem substRep (σ : Nat → Num) (i : Num) (x : Nat) :
    (represents i x).substN σ = represents (subTerm σ i) x := by
  simp only [represents, substN, sameAt, substEmbed]

theorem fitRep (hi : width i ≤ m) (hx : x < n) : (represents i x).Fits n m := by
  have h : (sameAt (x+1) 0).Fits (n+1) m := fitSame (by omega) (by omega)
  simp only [represents, Fits, obj, num] at h ⊢
  omega

def useRep (h : represents i x ∈ Γ)
    (next : Der (n+1) m (row i 0 :: sameAt (x+1) 0 :: Γ.map lift)) : Der n m Γ :=
  openBoth h next

def giveRep (hu : u < n) (r : row i u ∈ Γ) (e : sameAt x u ∈ Γ)
    (bad : (represents i x).neg ∈ Γ) : Der n m Γ := by
  unfold represents at bad
  apply instanceAt hu bad
  simp only [inst, rename, renameSameAt, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := row i u) (by simp [r]) (List.mem_cons_self ..)
  · exact clash (A := sameAt x u) (by simp [e]) (List.mem_cons_self ..)

def rowRep (hx : x < n) (r : row i x ∈ Γ) (bad : (represents i x).neg ∈ Γ) :
    Der n m Γ := by
  apply assertSame hx hx (sameRefl hx (List.mem_cons_self ..))
  exact giveRep hx (List.mem_cons_of_mem _ r) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ bad)

inductive Test where
  | equality
  | membership

namespace Test

def objTest : Test → Nat → Nat → F
  | equality => sameAt
  | membership => belongsAt

def numTest : Test → Num → Num → F
  | equality => numEq
  | membership => lt

theorem liftTest (t : Test) (x y : Nat) :
    (t.objTest x y).lift = t.objTest (x+1) (y+1) := by
  cases t
  · exact liftSame x y
  · exact liftBelongs x y

theorem fitTest (t : Test) (hx : x < n) (hy : y < n) : (t.objTest x y).Fits n m := by
  cases t
  · exact fitSame hx hy
  · exact fitBelongs hx hy

def transfer (t : Test) (hx : x < n) (hy : y < n) (hu : u < n) (hv : v < n)
    (l : sameAt u x ∈ Γ) (r : sameAt y v ∈ Γ)
    (pos : t.objTest x y ∈ Γ) (no : (t.objTest u v).neg ∈ Γ) : Der n m Γ := by
  cases t
  · exact sameCongr hx hy hu hv l r pos no
  · exact belongsCongr hx hy hu hv l r pos no

def onRows (t : Test) (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n) (hy : y < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ)
    (bad : ((t.objTest x y).iff (t.numTest i j)).neg ∈ Γ) : Der n m Γ := by
  cases t
  · exact equalityIff hi hj hx hy l r bad
  · exact orderIff hi hj hx hy l r bad

private def bridge (t : Test) (hi : width i ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (hu : u < n) (hv : v < n)
    (first : row i u ∈ Γ) (second : row j v ∈ Γ)
    (l : sameAt x u ∈ Γ) (r : sameAt y v ∈ Γ)
    (bad : ((t.objTest x y).iff (t.numTest i j)).neg ∈ Γ) : Der n m Γ := by
  have fit : ((t.objTest u v).iff (t.numTest i j)).Fits n m := by
    have h : (t.objTest u v).Fits n m := t.fitTest hu hv
    have g : (t.numTest i j).Fits n m := by
      cases t <;> exact ⟨Nat.zero_le _, Nat.max_le.mpr ⟨hi,hj⟩⟩
    simp only [F.iff, imp, Fits, num, obj] at h g ⊢
    omega
  refine cut fit ?_ (t.onRows hi hj hu hv (List.mem_cons_of_mem _ first)
    (List.mem_cons_of_mem _ second) (List.mem_cons_self ..))
  apply split (List.mem_cons_of_mem _ bad)
  · apply denyImp (List.mem_cons_self ..)
    apply assertSame hu hx
    · exact sameSymm hx hu (by simp [l]) (List.mem_cons_self ..)
    apply cut (t.fitTest hu hv)
    · apply useIff (A := t.objTest u v) (B := t.numTest i j)
        (by simp) (List.mem_cons_self ..)
      exact clash (A := t.numTest i j) (List.mem_cons_self ..) (by simp)
    exact t.transfer hx hy hu hv (by simp) (by simp [r]) (by simp) (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    apply useReverse (A := t.objTest u v) (B := t.numTest i j)
      (by simp) (List.mem_cons_self ..)
    apply assertSame hv hy
    · exact sameSymm hy hv (by simp [r]) (List.mem_cons_self ..)
    exact t.transfer hu hv hx hy (by simp [l]) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp)

theorem liftIff (t : Test) (x y : Nat) (i j : Num) :
    ((t.objTest x y).iff (t.numTest i j)).neg.lift =
    ((t.objTest (x+1) (y+1)).iff (t.numTest i j)).neg := by
  have h : (t.numTest i j).lift = t.numTest i j := by cases t <;> rfl
  have e := t.liftTest x y
  unfold lift at h e ⊢
  simp only [F.iff, imp, rename, e, h]

def onRepresentatives (t : Test) (hi : width i ≤ m) (hj : width j ≤ m)
    (hx : x < n) (hy : y < n) (l : represents i x ∈ Γ) (r : represents j y ∈ Γ)
    (bad : ((t.objTest x y).iff (t.numTest i j)).neg ∈ Γ) : Der n m Γ := by
  apply useRep l
  have rep := upMem r
  rw [lift, renameRep] at rep
  apply useRep (tail rep)
  have h := upMem (upMem bad)
  rw [liftIff, liftIff] at h
  exact t.bridge hi hj (x := x+2) (y := y+2) (u := 1) (v := 0)
    (by omega) (by omega) (by omega) (by omega)
    (upTwo (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (moreSame (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail h))

end Test
end TimeTravelZF.Aux.Rows
