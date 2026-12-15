import TimeTravelZF.InterpretedUnion

/-! The representative of X keeps exactly the raw members of a which
belong to X in the interpretation. Its definition may refer to X even
though the roof was chosen before X. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Power
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

def incl (x a : Nat) := all ((belongsAt 0 (x+1)).imp (belongsAt 0 (a+1)))
def screen (p b a : Nat) := all ((mem 0 (p+1)).iff (conj (mem 0 (b+1)) (subset 0 (a+1))))
def rep (q a x : Nat) := all ((mem 0 (q+1)).iff (conj (prec 0 (q+1))
  (conj (mem 0 (a+1)) (belongsAt 0 (x+1)))))

variable {n m q a x z b p : Nat} {Γ : Ctx}

theorem renameIncl (σ : Nat → Nat) (i j : Nat) : (incl i j).rename σ = incl (σ i) (σ j) := by
  simp only [incl, all, imp, rename, renameBelongs]
  rfl

theorem liftRep (i j k : Nat) : (rep i j k).lift = rep (i+1) (j+1) (k+1) := by
  simp only [rep, lift, all, F.iff, imp, rename, renameBelongs]
  rfl

theorem upRep {A B : F} (h : rep q a x ∈ Γ) :
    rep (q+1) (a+1) (x+1) ∈ A :: B :: Γ.map lift := by
  rw [← liftRep]
  exact upTwo h

theorem upIncl {A B : F} (h : incl x a ∈ Γ) :
    incl (x+1) (a+1) ∈ A :: B :: Γ.map lift := by
  rw [← renameIncl Nat.succ]
  exact upTwo h

def applyIncl (hz : z < n) (h : incl x a ∈ Γ) (pos : belongsAt z x ∈ Γ)
    (next : Der n m (belongsAt z a :: Γ)) : Der n m Γ := by
  unfold incl at h
  apply useAll hz h
  have e : ((belongsAt 0 (x+1)).imp (belongsAt 0 (a+1))).inst z =
      (belongsAt z x).imp (belongsAt z a) := by
    simp only [imp, inst, rename, renameBelongs]
    rfl
  rw [e]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  refine keep ?_ next
  intro X hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun w => List.mem_cons_of_mem _ w))

def readRep (hz : z < n) (h : rep q a x ∈ Γ)
    (next : Der n m ((mem z q).iff (conj (prec z q)
      (conj (mem z a) (belongsAt z x))) :: Γ)) : Der n m Γ := by
  unfold rep at h
  apply useAll hz h
  simp only [inst, F.iff, imp, rename, renameBelongs, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def unpackRep (hz : z < n) (h : rep q a x ∈ Γ) (pos : mem z q ∈ Γ)
    (next : Der n m (mem z a :: belongsAt z x :: Γ)) : Der n m Γ := by
  apply readRep hz h
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  apply unpack (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp [old]

def putRep (ha : a < n) (h : rep q a x ∈ Γ) (lt : prec a q ∈ Γ)
    (raw : mem 0 a ∈ Γ) (yes : belongsAt 0 x ∈ Γ) (bad : (mem 0 q).neg ∈ Γ) : Der n m Γ := by
  apply readRep (z := 0) (by omega) h
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact memberBelow (p := q) ha (by simp [raw]) (by simp [lt]) (List.mem_cons_self ..)
    · apply split (List.mem_cons_self ..)
      · exact clash (A := mem 0 a) (by simp [raw]) (List.mem_cons_self ..)
      · exact clash (A := belongsAt 0 x) (by simp [yes]) (List.mem_cons_self ..)
  · exact clash (A := (mem 0 q).neg) (by simp [bad]) (List.mem_cons_self ..)

def rawSubset (h : rep q a x ∈ Γ) (bad : (subset q a).neg ∈ Γ) : Der n m Γ := by
  unfold subset at bad
  apply challenge bad
  apply unpackRep (z := 0) (by omega) (upRep h) (List.mem_cons_self ..)
  exact clash (A := mem 0 (a+1)) (List.mem_cons_self ..)
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def admit (hq : q < n) (law : screen p b a ∈ Γ) (r : roof b ∈ Γ)
    (lt : prec q b ∈ Γ) (h : rep q a x ∈ Γ) (bad : (mem q p).neg ∈ Γ) : Der n m Γ := by
  unfold screen at law
  apply useAll hq law
  apply unpack (A := (mem q p).imp (conj (mem q b) (subset q a)))
    (B := (conj (mem q b) (subset q a)).imp (mem q p)) (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact cover (i := q) (b := b) (by simp [r]) (by simp [lt]) (List.mem_cons_self ..)
    · exact rawSubset (q := q) (a := a) (x := x) (by simp [h]) (List.mem_cons_self ..)
  · exact clash (A := (mem q p).neg) (by simp [bad]) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Power
