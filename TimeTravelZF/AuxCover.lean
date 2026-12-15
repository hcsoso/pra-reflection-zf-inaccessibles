import TimeTravelZF.AuxSeparation

/-! A cover is chosen once, before the subset to be copied is supplied.
The subset is an unrestricted parameter of the construction scheme. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

def subset (x i : Nat) := all (imp (mem 0 (x+1)) (mem 0 (i+1)))

def copyInside (b x : Nat) :=
  ex (conj (mem 0 (b+1)) (exactMembers (.mem 0 (x+1))))

def covers (b i : Nat) :=
  all ((subset 0 (i+1)).imp (copyInside (b+1) 0))

def coverExists (i : Nat) := ex (covers 0 (i+1))

namespace Der
variable {n m i b x : Nat} {Γ : Ctx}

def useAll {A : F} {j : Nat} (hj : j < n) (h : A.all ∈ Γ)
    (d : Der n m (A.inst j :: Γ)) : Der n m Γ := by
  apply instanceAt hj h
  apply doubleNeg (A := A.inst j) (List.mem_cons_self ..)
  refine keep ?_ d
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def denyAll {A : F} (h : A.all.neg ∈ Γ)
    (d : Der (n+1) m (A.neg :: Γ.map lift)) : Der n m Γ := by
  apply doubleNeg h
  apply witness (List.mem_cons_self ..)
  refine keep ?_ d
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

private def exactCopy (hi : i < n) (ap : prec (i+1) 0 ∈ Γ)
    (sub : subset (x+1) (i+1) ∈ Γ)
    (h : law (.mem 0 (x+1)) ∈ Γ) (bad : (exactMembers (.mem 0 (x+1))).neg ∈ Γ) :
    Der (n+1) m Γ := by
  unfold law at h
  unfold exactMembers at bad
  apply compareAll h bad
  apply trim (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have old : prec (i+2) 1 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) ap
  have sub' : subset (x+2) (i+2) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) sub
  apply useAll (Nat.succ_pos (n+1)) (A := imp (mem 0 (x+3)) (mem 0 (i+3))) (by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ sub'))))
  apply split (A := mem 0 (x+2)) (B := (mem 0 (i+2)).neg) (List.mem_cons_self ..)
  · exact clash (A := mem 0 (x+2)) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
  · apply doubleNeg (List.mem_cons_self ..)
    refine memberBelow (i := i+2) (p := 1) (by omega) (List.mem_cons_self ..) ?_ ?_
    · simp [old]
    · simp

def copySubset (hi : i < n) (hb : b < n) (hx : x < n)
    (r : roof b ∈ Γ) (ab : prec i b ∈ Γ) (sub : subset x i ∈ Γ)
    (bad : (copyInside b x).neg ∈ Γ) : Der n m Γ := by
  have sc : (ZF.Formula.mem 0 (x+1)).Scoped (n+1) := by simp [hx]
  apply withInsert hi hb sc r ab
  let A := conj (mem 0 (b+1)) (exactMembers (.mem 0 (x+1)))
  have deny : (ex (A.rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos n)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny)))
  rw [cancel]
  apply split (A := mem 0 (b+1)) (B := exactMembers (.mem 0 (x+1))) (List.mem_cons_self ..)
  · have rb : roof (b+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) r
    exact cover (i := 0) (b := b+1) (by simp [rb]) (by simp) (List.mem_cons_self ..)
  · have sb : subset (x+1) (i+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) sub
    exact exactCopy hi (by simp) (by simp [sb]) (by simp) (List.mem_cons_self ..)

def fixedCover (hi : i < n) (hb : b < n) (r : roof b ∈ Γ) (ab : prec i b ∈ Γ)
    (bad : (covers b i).neg ∈ Γ) : Der n m Γ := by
  unfold covers at bad
  apply denyAll bad
  apply denyImp (List.mem_cons_self ..)
  have rb : roof (b+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) r
  have up : prec (i+1) (b+1) ∈ Γ.map lift := List.mem_map_of_mem (f := lift) ab
  exact copySubset (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hb) (Nat.succ_pos _)
    (by simp [rb]) (by simp [up]) (List.mem_cons_self ..) (by simp)

def getCover (hi : i < n) (bad : (coverExists i).neg ∈ Γ) : Der n m Γ := by
  apply withRoof hi
  have deny : (ex ((covers 0 (i+1)).rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny))
  rw [cancel]
  exact fixedCover (Nat.succ_lt_succ hi) (Nat.succ_pos _) (by simp) (by simp)
    (List.mem_cons_self ..)

end Der
end TimeTravelZF.Aux
