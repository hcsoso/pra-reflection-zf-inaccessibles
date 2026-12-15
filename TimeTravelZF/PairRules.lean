import TimeTravelZF.AuxPairs

/-! Elimination and introduction of the raw pair predicate in §2.
Cuts expose ordinary atomic assertions to later steps. -/

set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

def pairAt (a b s : Nat) := embed (ZF.Omega.pair a b s)
def orderedAt (a b p : Nat) := embed (ZF.Omega.ordered a b p)

namespace Der
variable {n m i j k a b s u : Nat} {Γ : Ctx} {A B : F}

def assertMem (hi : i < n) (hj : j < n) (proof : Der n m ((mem i j).neg :: Γ))
    (next : Der n m (mem i j :: Γ)) : Der n m Γ :=
  cut (A := mem i j) (by simp only [Fits, obj, num]; omega) next proof

def assertEq (hi : i < n) (hj : j < n) (proof : Der n m ((eq i j).neg :: Γ))
    (next : Der n m (eq i j :: Γ)) : Der n m Γ :=
  cut (A := eq i j) (by simp only [Fits, obj, num]; omega) next proof

def symmEq (hi : i < n) (e : eq i j ∈ Γ) (bad : (eq j i).neg ∈ Γ) : Der n m Γ := by
  apply assertEq hi hi (refl (List.mem_cons_self ..))
  exact eqCoord (List.mem_cons_of_mem _ e) (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)

def useImp (h : A.imp B ∈ Γ) (ha : A ∈ Γ) (d : Der n m (B :: Γ)) : Der n m Γ := by
  apply split h
  · exact clash (List.mem_cons_of_mem _ ha) (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  refine keep ?_ d
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def useIff (h : A.iff B ∈ Γ) (ha : A ∈ Γ) (d : Der n m (B :: Γ)) : Der n m Γ := by
  apply unpack h
  apply useImp (A := A) (B := B) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  refine keep ?_ d
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · simp [old]

def casesOr (h : (conj A.neg B.neg).neg ∈ Γ) (l : Der n m (A :: Γ))
    (r : Der n m (B :: Γ)) : Der n m Γ := by
  apply split h
  · apply doubleNeg (List.mem_cons_self ..)
    refine keep ?_ l
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]
  · apply doubleNeg (List.mem_cons_self ..)
    refine keep ?_ r
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]

private def alternativesAt (u a b : Nat) := (conj (eq u a).neg (eq u b).neg).neg

private def readPair (hu : u < n) (h : pairAt a b s ∈ Γ)
    (d : Der n m ((mem u s).iff (alternativesAt u a b) :: Γ)) : Der n m Γ :=
  useAll (A := (mem 0 (s+1)).iff (alternativesAt 0 (a+1) (b+1))) hu h d

def pairCases (hu : u < n) (h : pairAt a b s ∈ Γ) (hs : mem u s ∈ Γ)
    (l : Der n m (eq u a :: Γ)) (r : Der n m (eq u b :: Γ)) : Der n m Γ := by
  apply readPair hu h
  apply useIff (A := mem u s) (B := alternativesAt u a b)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ hs)
  apply casesOr (A := eq u a) (B := eq u b) (List.mem_cons_self ..)
  · refine keep ?_ l
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]
  · refine keep ?_ r
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]

def pairPut (hu : u < n) (h : pairAt a b s ∈ Γ)
    (side : u = a ∨ u = b) (bad : (mem u s).neg ∈ Γ) : Der n m Γ := by
  apply readPair hu h
  apply unpack (A := (mem u s).imp (alternativesAt u a b))
    (B := (alternativesAt u a b).imp (mem u s)) (List.mem_cons_self ..)
  apply split (A := alternativesAt u a b) (B := (mem u s).neg) (by simp [imp])
  · apply doubleNeg (A := (eq u a).neg.conj (eq u b).neg) (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    exact refl (i := u) (by rcases side with rfl | rfl <;> simp)
  · exact clash (A := (mem u s).neg) (by simp [bad]) (List.mem_cons_self ..)

end Der
end TimeTravelZF.Aux
