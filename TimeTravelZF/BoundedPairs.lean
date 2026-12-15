import TimeTravelZF.PairCoordinates

/-! A cover supplies an object with the same raw members as a chosen
pair. Only the membership equivalence is used, never equality of the
two representatives. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

def boundedPair (a b c : Nat) :=
  ex (conj (mem 0 (c+1)) (pairAt (a+1) (b+1) 0))

def boundedOrdered (a b d : Nat) :=
  ex (conj (mem 0 (d+1)) (orderedAt (a+1) (b+1) 0))

namespace Der
variable {n m a b s t v c d : Nat} {Γ : Ctx} {A B C : F}

def useReverse (h : A.iff B ∈ Γ) (hb : B ∈ Γ) (next : Der n m (A :: Γ)) :
    Der n m Γ := by
  apply unpack h
  apply useImp (A := B) (B := A) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · simp [old]

def chainIff (h : A.iff B ∈ Γ) (k : B.iff C ∈ Γ) (bad : (A.iff C).neg ∈ Γ) :
    Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    apply useIff (A := A) (B := B) (by simp [h]) (List.mem_cons_self ..)
    apply useIff (A := B) (B := C) (by simp [k]) (List.mem_cons_self ..)
    exact clash (A := C) (List.mem_cons_self ..) (by simp)
  · apply denyImp (List.mem_cons_self ..)
    apply useReverse (A := B) (B := C) (by simp [k]) (List.mem_cons_self ..)
    apply useReverse (A := A) (B := B) (by simp [h]) (List.mem_cons_self ..)
    exact clash (A := A) (List.mem_cons_self ..) (by simp)

def chainAll (h : (A.iff B).all ∈ Γ) (k : (B.iff C).all ∈ Γ)
    (bad : (A.iff C).all.neg ∈ Γ) : Der n m Γ := by
  apply compareAll h bad
  have old : ((B.iff C).rename (ZF.up Nat.succ)).all ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) k
  apply useAll (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))
  rw [cancel]
  exact chainIff (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private def pairSubset (h : pairAt a b s ∈ Γ) (ha : mem a v ∈ Γ) (hb : mem b v ∈ Γ)
    (bad : (subset s v).neg ∈ Γ) : Der n m Γ := by
  unfold subset at bad
  apply denyAll bad
  apply denyImp (List.mem_cons_self ..)
  have hp : pairAt (a+1) (b+1) (s+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) h
  have ma : mem (a+1) (v+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) ha
  have mb : mem (b+1) (v+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) hb
  apply pairCases (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hp))) (List.mem_cons_self ..)
  · exact eqMember (b := v+1) (List.mem_cons_self ..) (by simp [ma]) (by simp)
  · exact eqMember (b := v+1) (List.mem_cons_self ..) (by simp [mb]) (by simp)

private def copiedPair (h : pairAt a b s ∈ Γ)
    (same : ((mem 0 1).iff (mem 0 (s+1))).all ∈ Γ) (bad : (pairAt a b 0).neg ∈ Γ) :
    Der n m Γ :=
  chainAll (A := mem 0 1) (B := mem 0 (s+1))
    (C := (conj (eq 0 (a+1)).neg (eq 0 (b+1)).neg).neg) same h bad

private def useCopy (hp : pairAt a b s ∈ Γ)
    (copy : copyInside c s ∈ Γ) (bad : (boundedPair a b c).neg ∈ Γ) : Der n m Γ := by
  let A := conj (mem 0 (c+1)) (pairAt (a+1) (b+1) 0)
  have deny : (ex (A.rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  have old : pairAt (a+1) (b+1) (s+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) hp
  unfold copyInside at copy
  apply witness copy
  apply unpack (List.mem_cons_self ..)
  apply instanceAt (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ deny)))
  rw [cancel]
  apply split (A := mem 0 (c+1)) (B := pairAt (a+1) (b+1) 0) (List.mem_cons_self ..)
  · exact clash (A := mem 0 (c+1)) (by simp) (List.mem_cons_self ..)
  · exact copiedPair (a := a+1) (b := b+1) (s := s+1) (by simp [old])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))) (List.mem_cons_self ..)

private def boundGivenPair (hs : s < n) (hp : pairAt a b s ∈ Γ)
    (hc : covers c v ∈ Γ) (ma : mem a v ∈ Γ) (mb : mem b v ∈ Γ)
    (bad : (boundedPair a b c).neg ∈ Γ) : Der n m Γ := by
  unfold covers at hc
  apply useAll hs hc
  apply split (A := subset s v) (B := (copyInside c s).neg) (List.mem_cons_self ..)
  · exact pairSubset (a := a) (b := b) (s := s) (v := v)
      (by simp [hp]) (by simp [ma]) (by simp [mb]) (List.mem_cons_self ..)
  · apply doubleNeg (List.mem_cons_self ..)
    exact useCopy (a := a) (b := b) (s := s) (c := c) (by simp [hp])
      (List.mem_cons_self ..) (by simp [bad])

def getBoundedPair (ha : a < n) (hb : b < n)
    (hc : covers c v ∈ Γ) (ma : mem a v ∈ Γ) (mb : mem b v ∈ Γ)
    (bad : (boundedPair a b c).neg ∈ Γ) : Der n m Γ := by
  have fit : (rawPair a b).Fits n m := by
    simp only [rawPair, ZF.Omega.pair, ZF.Formula.all, ZF.Formula.iff, ZF.Formula.imp,
      ZF.Formula.disj, embed, Fits, obj, num]
    omega
  refine cut fit ?_ (pairing ha hb (List.mem_cons_self ..))
  apply witness (A := pairAt (a+1) (b+1) 0) (List.mem_cons_self ..)
  have up {X : F} (h : X ∈ Γ) : X.lift ∈
      pairAt (a+1) (b+1) 0 :: (rawPair a b :: Γ).map lift :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := lift) h))
  exact boundGivenPair (a := a+1) (b := b+1) (c := c+1) (v := v+1)
    (Nat.succ_pos n) (List.mem_cons_self ..) (up hc) (up ma) (up mb) (up bad)

def choosePair (ha : a < n) (hb : b < n) (bound : c < n)
    (hc : covers c v ∈ Γ) (ma : mem a v ∈ Γ) (mb : mem b v ∈ Γ)
    (next : Der (n+1) m (mem 0 (c+1) :: pairAt (a+1) (b+1) 0 :: Γ.map lift)) :
    Der n m Γ := by
  have fit : (boundedPair a b c).Fits n m := by
    simp only [boundedPair, pairAt, ZF.Omega.pair, ZF.Formula.all, ZF.Formula.iff,
      ZF.Formula.imp, ZF.Formula.disj, embed, Fits, obj, num]
    omega
  refine cut fit ?_ (getBoundedPair ha hb (List.mem_cons_of_mem _ hc)
    (List.mem_cons_of_mem _ ma) (List.mem_cons_of_mem _ mb) (List.mem_cons_self ..))
  apply witness (A := conj (mem 0 (c+1)) (pairAt (a+1) (b+1) 0)) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons, List.map_cons] at hx ⊢
  exact hx.imp_right (fun h => h.imp_right fun old => Or.inr (Or.inr old))

end Der
end TimeTravelZF.Aux
