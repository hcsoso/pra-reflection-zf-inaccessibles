import TimeTravelZF.GraphAdjunction

/-! Adding an ordered pair preserves all old entries. Every other
entry must have the two prescribed coordinates up to equivalence. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m g f p i v y z x : Nat} {Γ : Ctx}

def giveEntry (hp : p < n) (member : belongsAt p f ∈ Γ) (pair : Relation.ordered.test i v p ∈ Γ)
    (bad : (entry f i v).neg ∈ Γ) : Der n m Γ := by
  apply instanceAt (A := conj (belongsAt 0 (f+1)) (Relation.ordered.test (i+1) (v+1) 0)) hp bad
  simp only [inst, rename, Agreement.renameBelongs, Relation.renameTest, ZF.push_zero,
    ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := belongsAt p f) (tail member) (List.mem_cons_self ..)
  exact clash (A := Relation.ordered.test i v p) (tail pair) (List.mem_cons_self ..)

def addMember (hx : x < n) (h : added g f p ∈ Γ)
    (pos : belongsAt x f ∈ Γ ∨ sameAt x p ∈ Γ) (bad : (belongsAt x g).neg ∈ Γ) : Der n m Γ := by
  apply readAdded hx h
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply doubleNeg (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    by_cases a : belongsAt x f ∈ Γ
    · exact clash (A := belongsAt x f) (by simp [a]) (List.mem_cons_self ..)
    exact clash (A := sameAt x p) (by simp [pos.resolve_left a])
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact clash (A := (belongsAt x g).neg) (by simp [bad]) (List.mem_cons_self ..)

def keepEntry (hg : g < n) (h : added g f p ∈ Γ)
    (pos : entry f i v ∈ Γ) (bad : (entry g i v).neg ∈ Γ) : Der n m Γ := by
  apply openEntry pos
  apply assertBelongs (i := 0) (j := g+1) (by omega) (by omega)
  · exact addMember (x := 0) (g := g+1) (f := f+1) (p := p+1) (by omega)
      (List.mem_cons_of_mem _ (by rw [← renameAdded Nat.succ]; exact upTwo h))
      (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
  exact giveEntry (p := 0) (by omega) (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (tail (shiftDeny (Relation.entry.liftTest ..) bad)))

def newEntry (hg : g < n) (hp : p < n) (h : added g f p ∈ Γ)
    (pair : Relation.ordered.test y z p ∈ Γ) (bad : (entry g y z).neg ∈ Γ) : Der n m Γ := by
  apply assertBelongs hp hg
  · apply assertSame hp hp (sameRefl hp (List.mem_cons_self ..))
    exact addMember hp (tail h) (Or.inr (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact giveEntry hp (List.mem_cons_self ..) (List.mem_cons_of_mem _ pair)
    (List.mem_cons_of_mem _ bad)

def addedCases (hx : x < n) (h : added g f p ∈ Γ) (yes : belongsAt x g ∈ Γ)
    (old : Der n m (belongsAt x f :: Γ)) (new : Der n m (sameAt x p :: Γ)) : Der n m Γ := by
  apply readAdded hx h
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ yes)
  apply casesOr (A := belongsAt x f) (B := sameAt x p) (List.mem_cons_self ..)
  · refine keep ?_ old
    intro X a
    exact List.mem_cons.mpr ((List.mem_cons.mp a).imp_right (fun q => tail q))
  · refine keep ?_ new
    intro X a
    exact List.mem_cons.mpr ((List.mem_cons.mp a).imp_right (fun q => tail q))

private def comparePair (hi : i < n) (hv : v < n) (hy : y < n) (hz : z < n)
    (hx : x < n) (hp : p < n) (a : Relation.ordered.test i v x ∈ Γ)
    (b : Relation.ordered.test y z p ∈ Γ) (eq : sameAt x p ∈ Γ)
    (bad : (conj (sameAt i y) (sameAt v z)).neg ∈ Γ) : Der n m Γ := by
  refine cut (Relation.ordered.fits hi hv hp) ?_ (Relation.ordered.move hi hv hx hi hv hp
    (List.mem_cons_of_mem _ eq) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl ⟨rfl,rfl⟩))
    (List.mem_cons_of_mem _ a) (List.mem_cons_self ..))
  apply identify hi hv hy hz hp (List.mem_cons_self ..) (List.mem_cons_of_mem _ b)
  apply split (List.mem_cons_of_mem _ (tail bad))
  · exact clash (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact clash (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def classify (hi : i < n) (hv : v < n) (hy : y < n) (hz : z < n) (hp : p < n)
    (h : added g f p ∈ Γ) (pair : Relation.ordered.test y z p ∈ Γ) (pos : entry g i v ∈ Γ)
    (old : (entry f i v).neg ∈ Γ) (new : (conj (sameAt i y) (sameAt v z)).neg ∈ Γ) :
    Der n m Γ := by
  apply openEntry pos
  apply addedCases (x := 0) (g := g+1) (f := f+1) (p := p+1) (by omega)
    (by rw [← renameAdded Nat.succ]; exact upTwo h) (List.mem_cons_self ..)
  · exact giveEntry (p := 0) (by omega) (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (tail (shiftDeny (Relation.entry.liftTest ..) old)))
  have deny := upMem new
  simp only [lift, rename, renameSameAt] at deny
  exact comparePair (i := i+1) (v := v+1) (y := y+1) (z := z+1) (x := 0) (p := p+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (by rw [← Relation.liftTest]; exact upTwo pair))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail deny))

def equivalentEntry (hg : g < n) (hi : i < n) (hv : v < n) (hy : y < n) (hz : z < n)
    (e : sameAt i y ∈ Γ) (d : sameAt v z ∈ Γ) (pos : entry g y z ∈ Γ)
    (bad : (entry g i v).neg ∈ Γ) : Der n m Γ := by
  refine cut (Relation.entry.fits hg hi hz) ?_ (Relation.entry.move hg hy hz hg hi hz
    (List.mem_cons_of_mem _ e) (Or.inl rfl) (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inl rfl)
    (List.mem_cons_of_mem _ pos) (List.mem_cons_self ..))
  exact Relation.entry.move hg hi hz hg hi hv (List.mem_cons_of_mem _ d)
    (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr ⟨rfl,rfl⟩))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)

def entryLaw (hi : i < n) (hv : v < n) (hy : y < n) (hz : z < n) (hp : p < n) (hg : g < n)
    (h : added g f p ∈ Γ) (pair : Relation.ordered.test y z p ∈ Γ)
    (bad : ((entry g i v).iff (either (entry f i v)
      (conj (sameAt i y) (sameAt v z)))).neg ∈ Γ) : Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    apply doubleNeg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    apply unpack (List.mem_cons_self ..)
    exact classify hi hv hy hz hp (tail (tail (tail h))) (tail (tail (tail pair)))
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    apply casesOr (A := entry f i v) (B := conj (sameAt i y) (sameAt v z)) (List.mem_cons_self ..)
    · exact keepEntry hg (tail (tail h)) (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
    apply unpack (List.mem_cons_self ..)
    refine cut (Relation.entry.fits hg hy hz) ?_ (newEntry (f := f) hg hp
      (by simp [h]) (by simp [pair]) (List.mem_cons_self ..))
    exact equivalentEntry hg hi hv hy hz (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..) (by simp)

end TimeTravelZF.Aux.Trace
