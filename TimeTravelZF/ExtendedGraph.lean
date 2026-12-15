import TimeTravelZF.ExtendedFunction

/-! Every old pair still has an allowed index. An object equivalent to
the adjoined pair has the same presentation with the new terminal index. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f g p r y z i v x : Nat} {Γ : Ctx}

def presented (x y : Nat) := ex (ex (conj (alternative 1 (y+2)) (Relation.ordered.test 1 0 (x+2))))

theorem liftPresented (x y : Nat) : (presented x y).lift = presented (x+1) (y+1) := by
  simp only [presented, lift, rename, renameIndex, Relation.renameTest]
  rfl

def givePresentation (hi : i < n) (hv : v < n)
    (pair : Relation.ordered.test i v x ∈ Γ) (bad : (presented x y).neg ∈ Γ)
    (idx : Der n m ((alternative i y).neg :: Γ)) : Der n m Γ := by
  unfold presented at bad
  apply instanceAt hi bad
  simp only [inst, rename, renameIndex, Relation.renameTest, ZF.push_zero,
    ZF.push_succ, ZF.up_succ, ZF.up_zero, id_eq]
  apply instanceAt hv (List.mem_cons_self ..)
  simp only [inst, rename, renameIndex, Relation.renameTest, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · refine keep ?_ idx
    intro X a
    exact List.mem_cons.mpr ((List.mem_cons.mp a).imp_right (fun q => tail q))
  exact clash (A := Relation.ordered.test i v x) (List.mem_cons_of_mem _ (tail pair))
    (List.mem_cons_self ..)

def terminalPresentation (hx : x < n) (hy : y < n) (hz : z < n) (hp : p < n)
    (eq : sameAt x p ∈ Γ) (pair : Relation.ordered.test y z p ∈ Γ)
    (bad : (presented x y).neg ∈ Γ) : Der n m Γ := by
  refine cut (Relation.ordered.fits hy hz hx) ?_ (Relation.ordered.move hy hz hp hy hz hx
    (List.mem_cons_of_mem _ eq) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr ⟨rfl,rfl⟩))
    (List.mem_cons_of_mem _ pair) (List.mem_cons_self ..))
  apply givePresentation hy hz (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)
  apply doubleNeg (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  exact sameRefl hy (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def oldPresentation (hx : x < n) (h : graph f r ∈ Γ) (s : successor y r ∈ Γ)
    (pos : belongsAt x f ∈ Γ) (bad : (presented x y).neg ∈ Γ) : Der n m Γ := by
  unfold graph at h
  apply unpack h
  apply readCover hx (List.mem_cons_self ..) (tail pos)
  apply givePresentation (i := 1) (v := 0) (x := x+2) (y := y+2) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (shiftDeny (liftPresented ..) (shiftDeny (liftPresented ..) (tail bad))))
  have lifted := upMem (upMem (tail (B := covered f r) (C := functional f r) s))
  rw [liftSuccessor, liftSuccessor] at lifted
  apply doubleNeg (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply readSuccessor (u := 1) (by omega) (tail (tail (tail lifted)))
  apply useReverse (List.mem_cons_self ..) (by simp)
  exact clash (A := belongsAt 1 (y+2)) (List.mem_cons_self ..) (tail (List.mem_cons_self ..))

namespace Extension

variable (h : Extension n Γ f g p r y z)
include h

def coverage (bad : (covered g y).neg ∈ Γ) : Der n m Γ := by
  apply challenge (A := belongsAt 0 (g+1)) (B := presented 0 (y+1)) bad
  apply addedCases (x := 0) (by omega) h.up.adj (List.mem_cons_self ..)
  · exact oldPresentation (x := 0) (by omega) (h.up.cons _).old (h.up.cons _).step
      (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
  · exact terminalPresentation (x := 0) (by omega) (Nat.succ_lt_succ h.hy) (Nat.succ_lt_succ h.hz) (Nat.succ_lt_succ h.hp)
      (List.mem_cons_self ..) (h.up.cons _).pair (tail (List.mem_cons_self ..))

def valid (bad : (graph g y).neg ∈ Γ) : Der n m Γ := by
  unfold graph at bad
  apply split bad
  · exact (h.cons _).coverage (List.mem_cons_self ..)
  · exact (h.cons _).functionality (List.mem_cons_self ..)

end Extension
end TimeTravelZF.Aux.Trace
