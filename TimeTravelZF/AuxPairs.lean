import TimeTravelZF.AuxCover
import TimeTravelZF.OmegaGraphs

/-! Raw pairs and transitive envelopes. None of the arguments uses
extensionality of the raw membership relation. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

def closedUnderMembers (b : Nat) :=
  all (all (imp (conj (mem 1 (b+2)) (mem 0 1)) (mem 0 (b+2))))

def envelope (i j : Nat) :=
  ex (conj (mem (i+1) 0) (conj (mem (j+1) 0) (closedUnderMembers 0)))

def rawPair (i j : Nat) := embed (.ex (ZF.Omega.pair (i+1) (j+1) 0))

namespace Der
variable {n m i j b : Nat} {Γ : Ctx}

def withCommon (hi : i < n) (hj : j < n)
    (d : Der (n+1) m (roof 0 :: prec (i+1) 0 :: prec (j+1) 0 :: Γ.map lift)) :
    Der n m Γ := by
  have fit : (common i j).Fits n m := by
    simp only [common, Fits, obj, num]; omega
  refine cut fit ?_ (commonRoof (List.mem_cons_self ..))
  apply witness (A := conj (roof 0) (conj (prec (i+1) 0) (prec (j+1) 0))) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply unpack (A := prec (i+1) 0) (B := prec (j+1) 0) (by simp)
  refine keep ?_ d
  intro X h
  simp only [List.mem_cons, List.map_cons] at h ⊢
  rcases h with rfl | rfl | rfl | h <;> simp_all

def roofClosed (hb : b < n) (r : roof b ∈ Γ) (bad : (closedUnderMembers b).neg ∈ Γ) :
    Der n m Γ := by
  unfold closedUnderMembers at bad
  apply denyAll bad
  apply denyAll (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  have rb : roof (b+2) ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) r)
  have fit (i j : Nat) (hi : i < n+2) (hj : j < n+2) : (prec i j).Fits (n+2) m := by
    simp only [Fits, obj, num]; omega
  refine cut (fit 1 (b+2) (by omega) (by omega)) ?_
    (edge (i := 1) (j := b+2) (by simp) (List.mem_cons_self ..))
  refine cut (fit 0 (b+2) (by omega) (by omega)) ?_
    (memberBelow (i := 1) (p := b+2) (by omega) (by simp) (by simp) (List.mem_cons_self ..))
  exact cover (i := 0) (b := b+2) (by simp only [List.mem_cons, List.map_cons, rb, or_true]) (List.mem_cons_self ..) (by simp)

def getEnvelope (hi : i < n) (hj : j < n) (bad : (envelope i j).neg ∈ Γ) :
    Der n m Γ := by
  apply withCommon hi hj
  let A := conj (mem (i+1) 0) (conj (mem (j+1) 0) (closedUnderMembers 0))
  have deny : (ex (A.rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos n)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny)))
  rw [cancel]
  apply split (A := mem (i+1) 0) (B := conj (mem (j+1) 0) (closedUnderMembers 0))
    (List.mem_cons_self ..)
  · exact cover (i := i+1) (b := 0) (by simp) (by simp) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact cover (i := j+1) (b := 0) (by simp) (by simp) (List.mem_cons_self ..)
  exact roofClosed (Nat.succ_pos n) (by simp) (List.mem_cons_self ..)

private def transfer (hi : i < n) (hb : b < n) (r : roof b ∈ Γ)
    (lt : prec i b ∈ Γ) (e : eq 0 i ∈ Γ) (bad : (mem 0 b).neg ∈ Γ) : Der n m Γ := by
  have fit : (mem i b).Fits n m := by simp only [Fits, obj, num]; omega
  refine cut fit ?_ (cover (List.mem_cons_of_mem _ r) (List.mem_cons_of_mem _ lt)
    (List.mem_cons_self ..))
  exact eqMember (List.mem_cons_of_mem _ e) (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)

private def alternatives (hi : i < n) (hj : j < n) (hb : b < n) (r : roof b ∈ Γ)
    (left : prec i b ∈ Γ) (right : prec j b ∈ Γ)
    (either : (conj (eq 0 i).neg (eq 0 j).neg).neg ∈ Γ) (bad : (mem 0 b).neg ∈ Γ) :
    Der n m Γ := by
  apply split either
  · apply doubleNeg (List.mem_cons_self ..)
    exact transfer hi hb (by simp [r]) (by simp [left]) (List.mem_cons_self ..) (by simp [bad])
  · apply doubleNeg (List.mem_cons_self ..)
    exact transfer hj hb (by simp [r]) (by simp [right]) (List.mem_cons_self ..) (by simp [bad])

private def pairOnRoof (hi : i < n) (hj : j < n) (hb : b < n)
    (r : roof b ∈ Γ) (left : prec i b ∈ Γ) (right : prec j b ∈ Γ)
    (bad : (rawPair i j).neg ∈ Γ) : Der n m Γ := by
  let B := (ZF.Formula.eq 0 (i+1)).disj (.eq 0 (j+1))
  have sc : B.Scoped (n+1) := by simp [B, hi, hj]
  have fit : (separation b B).Fits n m := by
    simp only [separation, test, exactMembers, all, F.iff, imp, B, ZF.Formula.disj,
      Fits, obj, num, embed, rename, ZF.up_zero, ZF.up_succ]
    omega
  refine cut fit ?_ (separate hb sc (List.mem_cons_self ..))
  apply witness (A := exactMembers (test b B)) (List.mem_cons_self ..)
  let A := embed (ZF.Omega.pair (i+1) (j+1) 0)
  have deny : (ex (A.rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny))
  rw [cancel]
  let C := (conj (eq 0 (i+2)).neg (eq 0 (j+2)).neg).neg
  apply compareAll (A := (mem 0 1).iff ((mem 0 (b+2)).conj C)) (B := (mem 0 1).iff C)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  apply trim (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have rb : roof (b+2) ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) r)
  have l : prec (i+2) (b+2) ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) left)
  have t : prec (j+2) (b+2) ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) right)
  exact alternatives (i := i+2) (j := j+2) (b := b+2) (by omega) (by omega) (by omega)
    (by simp only [List.mem_cons, List.map_cons, rb, or_true]) (by simp only [List.mem_cons, List.map_cons, l, or_true]) (by simp only [List.mem_cons, List.map_cons, t, or_true]) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def pairing (hi : i < n) (hj : j < n) (bad : (rawPair i j).neg ∈ Γ) : Der n m Γ := by
  apply withCommon hi hj
  have deny : (rawPair (i+1) (j+1)).neg ∈ Γ.map lift := List.mem_map_of_mem (f := lift) bad
  exact pairOnRoof (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_pos n)
    (by simp) (by simp) (by simp) (by simp [deny])

end Der
end TimeTravelZF.Aux
