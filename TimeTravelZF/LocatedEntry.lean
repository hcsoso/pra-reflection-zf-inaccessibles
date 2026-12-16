import TimeTravelZF.TraceConstruction

/-! A correct entry may use any representative of the index. This
allows the next trace witness to be used without changing its index. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f x y z r w : Nat} {Γ : Ctx} {p i j k q : Num}

def located (f : Nat) (i q : Num) :=
  ex (ex (conj (represents i 1) (conj (entry (f+2) 1 0) (represents q 0))))

theorem fitLocated (hf : f < n) (hi : width i ≤ m) (hq : width q ≤ m) :
    (located f i q).Fits n m := by
  have a : (represents i 1).Fits (n+2) m := fitRep hi (by omega)
  have b : (entry (f+2) 1 0).Fits (n+2) m := Relation.entry.fits (by omega) (by omega) (by omega)
  have c : (represents q 0).Fits (n+2) m := fitRep hq (by omega)
  simp only [located, Fits, obj, num] at a b c ⊢
  omega

theorem renLocated (σ : Nat → Nat) (f : Nat) (i q : Num) :
    (located f i q).rename σ = located (σ f) i q := by
  simp only [located, entry, rename, renameRep, Relation.renameTest]
  rfl

theorem subLocated (σ : Nat → Num) (f : Nat) (i q : Num) :
    (located f i q).substN σ = located f (subTerm σ i) (subTerm σ q) := by
  simp only [located, entry, Relation.test, substN, substRep, substEmbed]

def locate (hr : r < n) (hw : w < n) (a : entry f r w ∈ Γ)
    (bad : (located f i q).neg ∈ Γ)
    (index : Der n m ((represents i r).neg :: Γ))
    (value : Der n m ((represents q w).neg :: Γ)) : Der n m Γ := by
  unfold located at bad
  apply instanceAt hr bad
  simp only [inst, entry, rename, renameRep, Relation.renameTest, ZF.push_zero,
    ZF.push_succ, ZF.up_succ, ZF.up_zero, id_eq]
  apply instanceAt hw (List.mem_cons_self ..)
  simp only [inst, rename, renameRep, Relation.renameTest, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · refine keep ?_ index
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun t => tail t))
  apply split (List.mem_cons_self ..)
  · exact clash (A := entry f r w) (tail (tail a)) (List.mem_cons_self ..)
  refine keep ?_ value
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun t => List.mem_cons_of_mem _ (tail t)))

def membershipOfLt (hi : width i ≤ m) (hj : width j ≤ m) (hr : r < n) (hy : y < n)
    (a : represents i r ∈ Γ) (b : represents j y ∈ Γ) (small : lt i j ∈ Γ)
    (bad : (belongsAt r y).neg ∈ Γ) : Der n m Γ := by
  have fit : ((belongsAt r y).iff (lt i j)).Fits n m := by
    have h : (belongsAt r y).Fits n m := fitBelongs hr hy
    simp only [F.iff, imp, Fits, obj, num] at h ⊢
    omega
  refine cut fit ?_ (Test.membership.onRepresentatives hi hj hr hy (List.mem_cons_of_mem _ a)
    (List.mem_cons_of_mem _ b) (List.mem_cons_self ..))
  apply useReverse (List.mem_cons_self ..) (List.mem_cons_of_mem _ small)
  exact clash (List.mem_cons_self ..) (tail bad)

def endpoint (hf : f < n) (hy : y < n) (hz : z < n) (hj : width j ≤ m)
    (h : graph f y ∈ Γ) (b : represents j y ∈ Γ) (a : entry f y z ∈ Γ)
    (found : located f j q ∈ Γ) (bad : (represents q z).neg ∈ Γ) : Der n m Γ := by
  unfold located at found
  apply openThree found
  have old := upMem (upMem h)
  have arg := upMem (upMem b)
  have last := upMem (upMem a)
  have deny := upMem (upMem bad)
  rw [liftGraph, liftGraph] at old
  rw [liftRep, liftRep] at arg
  simp only [entry, Relation.liftTest] at last
  simp only [lift, rename, renameRep] at deny
  apply assertSame (a := 1) (b := y+2) (by omega) (by omega)
  · exact giveVariable hj (x := 1) (y := y+2) (by omega) (by omega)
      (tail (tail arg)) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact readTerminal (f := f+2) (i := 1) (y := y+2) (u := 0) (w := z+2) (t := q)
    (by omega) (by omega) (by omega) (by omega) (by omega) (tail (tail old))
    (List.mem_cons_self ..) (tail (List.mem_cons_self ..)) (tail (tail last))
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (tail (tail deny))

def within (i j : Num) := either (lt i j) (numEq i j)

def beforeEnd (hi : width i ≤ m) (hj : width j ≤ m) (hk : width k ≤ m)
    (e : numEq i (.succ k) ∈ Γ) (h : within i j ∈ Γ) (bad : (lt k j).neg ∈ Γ) :
    Der n m Γ := by
  apply casesOr (A := lt i j) (B := numEq i j) h
  · apply openGap hi hj (List.mem_cons_self ..)
    let K := subTerm nextVar k
    apply assertNumberEq (i := .add (.succ K) (.succ (.var 0)))
      (j := .succ (.add K (.succ (.var 0)))) (by
        have w := widthNext k hk
        exact Nat.max_le.mpr ⟨w, Nat.succ_le_succ (Nat.zero_le _)⟩) (by
        have w := widthNext k hk
        exact Nat.max_le.mpr ⟨w, Nat.succ_le_succ (Nat.zero_le _)⟩)
    · exact succAdd (widthNext k hk) (t := .succ (.var 0)) (by simp [width]) (List.mem_cons_self ..)
    refine putGap (widthNext k hk) (widthNext j hj) (z := .succ (.var 0)) (by simp [width]) ?_
      (tail (upN (List.mem_cons_of_mem _ bad)))
    exact (((Calculation.addSucc K (.succ (.var 0))).trans (.symm (.hyp (List.mem_cons_self ..)))).trans
      (.add (.symm (.hyp (tail (upN (List.mem_cons_of_mem _ e))))) (.refl _))).trans
      (.hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · refine putGap hk hj (z := .zero) (Nat.zero_le _) ?_ (List.mem_cons_of_mem _ bad)
    exact (((Calculation.addSucc k .zero).trans (.succ (.addZero k))).trans
      (.symm (.hyp (List.mem_cons_of_mem _ e)))).trans (.hyp (List.mem_cons_self ..))

end TimeTravelZF.Aux.Trace
