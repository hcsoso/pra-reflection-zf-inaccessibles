import TimeTravelZF.BisimReplies

/-! Join two relations at a common right coordinate. Only the endpoints
are bounded. Neither the middle coordinate nor its replies need belong
to the transitive envelope. Slot h is the code, h+1 the envelope, and
h+2, h+3 are the two original relations G,F respectively. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Join
open F Der TimeTravelZF.Aux.Relation

def matrix : ZF.Formula :=
  .ex (.conj (ZF.Omega.entry 5 1 0) (ZF.Omega.entry 4 2 0))

def middle (h i j : Nat) :=
  ex (conj (entry (h+4) (i+1) 0) (entry (h+3) (j+1) 0))

def restricted (h i j : Nat) :=
  conj (mem i (h+1)) (conj (mem j (h+1)) (middle h i j))

def law (h : Nat) :=
  all (all ((entry (h+2) 0 1).iff (restricted (h+2) 0 1)))

variable {n m i j h w : Nat} {Γ : Ctx}

def read (hi : i < n) (hj : j < n) (code : law h ∈ Γ)
    (next : Der n m ((entry h i j).iff (restricted h i j) :: Γ)) : Der n m Γ := by
  unfold law at code
  apply useAll hj code
  apply useAll (A := (entry (h+1) 0 (j+1)).iff (restricted (h+1) 0 (j+1)))
    hi (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def put (hi : i < n) (hj : j < n) (hw : w < n) (code : law h ∈ Γ)
    (x : mem i (h+1) ∈ Γ) (y : mem j (h+1) ∈ Γ)
    (l : entry (h+3) i w ∈ Γ) (r : entry (h+2) j w ∈ Γ)
    (bad : (entry h i j).neg ∈ Γ) : Der n m Γ := by
  apply read hi hj code
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (A := mem i (h+1)) (B := conj (mem j (h+1)) (middle h i j)) (List.mem_cons_self ..)
    · exact clash (A := mem i (h+1)) (by simp [x]) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (A := mem j (h+1)) (by simp [y]) (List.mem_cons_self ..)
    apply instanceAt (A := conj (entry (h+4) (i+1) 0) (entry (h+3) (j+1) 0)) hw
      (List.mem_cons_self ..)
    apply split (A := entry (h+3) i w) (B := entry (h+2) j w) (List.mem_cons_self ..)
    · exact clash (A := entry (h+3) i w) (by simp [l]) (List.mem_cons_self ..)
    · exact clash (A := entry (h+2) j w) (by simp [r]) (List.mem_cons_self ..)
  · exact clash (A := (entry h i j).neg) (by simp [bad]) (List.mem_cons_self ..)

def openMiddle (hi : i < n) (hj : j < n) (code : law h ∈ Γ)
    (pos : entry h i j ∈ Γ)
    (next : Der (n+1) m (entry (h+4) (i+1) 0 :: entry (h+3) (j+1) 0 ::
      mem (i+1) (h+2) :: mem (j+1) (h+2) :: Γ.map lift)) : Der n m Γ := by
  apply read hi hj code
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  apply unpack (A := mem i (h+1)) (B := conj (mem j (h+1)) (middle h i j)) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply openBoth (A := entry (h+4) (i+1) 0) (B := entry (h+3) (j+1) 0)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X hx
  simp only [List.map_cons, List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · simp [old]

/-- The same last step works whichever side supplied the challenge. -/
def finish (hi : i < n+10) (hj : j < n+10) (code : law 6 ∈ Γ)
    (closed : closedUnderMembers 7 ∈ Γ) (x : mem 5 7 ∈ Γ) (y : mem 4 7 ∈ Γ)
    (a : mem i 5 ∈ Γ) (b : mem j 4 ∈ Γ)
    (l : entry 9 i 1 ∈ Γ) (r : entry 8 j 1 ∈ Γ)
    (bad : (entry 6 i j).neg ∈ Γ) : Der (n+10) m Γ := by
  apply assertMem hi (j := 7) (by omega)
    (inside (i := 5) (v := 7) (by omega) hi (by simp [closed]) (by simp [x])
      (by simp [a]) (List.mem_cons_self ..))
  apply assertMem hj (j := 7) (by omega)
    (inside (i := 4) (v := 7) (by omega) hj (by simp [closed]) (by simp [y])
      (by simp [b]) (List.mem_cons_self ..))
  exact put (h := 6) (w := 1) hi hj (by omega) (by simp [code]) (by simp)
    (by simp) (by simp [l]) (by simp [r]) (by simp [bad])

end TimeTravelZF.Aux.Join
