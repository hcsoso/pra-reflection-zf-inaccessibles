import TimeTravelZF.AddedEntries

/-! The old domain is precisely the membership part of the new domain.
At those indices a competing entry must be old. At the successor itself
every competitor must agree with the adjoined value. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f g p r y z i v u : Nat} {Γ : Ctx}

theorem liftFunctional (f y : Nat) :
    (functional f y).lift = functional (f+1) (y+1) := by
  simp only [functional, lift, all, imp, rename, renameIndex, renameTotal]
  rfl

theorem liftGraph (f y : Nat) : (graph f y).lift = graph (f+1) (y+1) := by
  change conj (covered f y).lift (functional f y).lift = _
  rw [liftCovered, liftFunctional]
  rfl

structure Extension (n : Nat) (Γ : Ctx) (f g p r y z : Nat) : Prop where
  hf : f < n
  hg : g < n
  hp : p < n
  hr : r < n
  hy : y < n
  hz : z < n
  old : graph f r ∈ Γ
  step : successor y r ∈ Γ
  pair : Relation.ordered.test y z p ∈ Γ
  adj : added g f p ∈ Γ

def useTotal (hi : i < n) (h : graph f r ∈ Γ) (idx : alternative i r ∈ Γ)
    (next : Der n m (totalAt f i :: Γ)) : Der n m Γ := by
  unfold graph functional at h
  apply unpack h
  apply useAll hi (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [inst, imp, rename, renameIndex, renameTotal, ZF.push_zero, ZF.push_succ, id_eq]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail idx))
  refine keep ?_ next
  intro X hX
  exact List.mem_cons.mpr ((List.mem_cons.mp hX).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))

def denyTotal (hv : v < n) (bad : (totalAt f i).neg ∈ Γ)
    (absent : Der n m ((entry f i v).neg :: Γ))
    (competitor : Der n m ((uniqueAt f i v).neg :: Γ)) : Der n m Γ := by
  unfold totalAt at bad
  apply instanceAt hv bad
  simp only [inst, entry, rename, Relation.renameTest, renameUnique, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · refine keep ?_ absent
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))
  · refine keep ?_ competitor
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))

def disjoint (hi : i < n) (hy : y < n) (pos : belongsAt i y ∈ Γ)
    (e : sameAt i y ∈ Γ) : Der n m Γ := by
  apply assertBelongs hi hi
  · apply assertSame hy hi
    · exact sameSymm hi hy (tail e) (List.mem_cons_self ..)
    exact transportRight hi hy hi (List.mem_cons_self ..) (tail pos)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact Singleton.noSelf hi (List.mem_cons_self ..)

namespace Extension

variable (h : Extension n Γ f g p r y z)
include h

theorem cons (A : F) : Extension n (A :: Γ) f g p r y z :=
  ⟨h.hf,h.hg,h.hp,h.hr,h.hy,h.hz,List.mem_cons_of_mem _ h.old,
    List.mem_cons_of_mem _ h.step,List.mem_cons_of_mem _ h.pair,List.mem_cons_of_mem _ h.adj⟩

theorem shift : Extension (n+1) (Γ.map lift) (f+1) (g+1) (p+1) (r+1) (y+1) (z+1) := by
  refine ⟨Nat.succ_lt_succ h.hf,Nat.succ_lt_succ h.hg,Nat.succ_lt_succ h.hp,
    Nat.succ_lt_succ h.hr,Nat.succ_lt_succ h.hy,Nat.succ_lt_succ h.hz,?_,?_,?_,?_⟩
  · rw [← liftGraph]; exact upMem h.old
  · rw [← liftSuccessor]; exact upMem h.step
  · rw [← Relation.liftTest]; exact upMem h.pair
  · rw [← renameAdded Nat.succ]; exact upMem h.adj

theorem up {A B : F} :
    Extension (n+1) (A :: B :: Γ.map lift) (f+1) (g+1) (p+1) (r+1) (y+1) (z+1) :=
  (h.shift.cons B).cons A

def recover (hi : i < n) (hv : v < n) (pos : belongsAt i y ∈ Γ)
    (a : entry g i v ∈ Γ) (bad : (entry f i v).neg ∈ Γ) : Der n m Γ := by
  have fit : (conj (sameAt i y) (sameAt v z)).Fits n m := by
    have l : (sameAt i y).Fits n m := fitSame hi h.hy
    have b : (sameAt v z).Fits n m := fitSame hv h.hz
    simp only [Fits, obj, num, Nat.max_le] at l b ⊢
    exact ⟨⟨l.1,b.1⟩,⟨l.2,b.2⟩⟩
  refine cut fit ?_ (classify hi hv h.hy h.hz h.hp (List.mem_cons_of_mem _ h.adj)
    (List.mem_cons_of_mem _ h.pair) (List.mem_cons_of_mem _ a)
    (List.mem_cons_of_mem _ bad) (List.mem_cons_self ..))
  apply unpack (List.mem_cons_self ..)
  exact disjoint hi h.hy (List.mem_cons_of_mem _ (tail pos)) (List.mem_cons_self ..)

def atEnd (hi : i < n) (hv : v < n) (eq : sameAt i y ∈ Γ)
    (a : entry g i v ∈ Γ) (bad : (sameAt v z).neg ∈ Γ) : Der n m Γ := by
  refine cut (Relation.entry.fits h.hf hi hv) ?_ ?_
  · exact freshIndex hi hv h.hr h.hy (List.mem_cons_of_mem _ h.old)
      (List.mem_cons_of_mem _ h.step) (List.mem_cons_self ..) (List.mem_cons_of_mem _ eq)
  have fit : (conj (sameAt i y) (sameAt v z)).Fits n m := by
    have l : (sameAt i y).Fits n m := fitSame hi h.hy
    have b : (sameAt v z).Fits n m := fitSame hv h.hz
    simp only [Fits, obj, num, Nat.max_le] at l b ⊢
    exact ⟨⟨l.1,b.1⟩,⟨l.2,b.2⟩⟩
  refine cut fit ?_ (classify hi hv h.hy h.hz h.hp (tail h.adj)
    (tail h.pair) (tail a) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..))
  apply unpack (List.mem_cons_self ..)
  exact clash (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail bad))

def lastTotal (hi : i < n) (eq : sameAt i y ∈ Γ) (bad : (totalAt g i).neg ∈ Γ) :
    Der n m Γ := by
  apply denyTotal h.hz bad
  · refine cut (Relation.entry.fits h.hg h.hy h.hz) ?_ (newEntry h.hg h.hp
      (tail h.adj) (tail h.pair) (List.mem_cons_self ..))
    exact Relation.entry.move h.hg h.hy h.hz h.hg hi h.hz (tail eq)
      (Or.inl rfl) (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inl rfl) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply challenge (A := entry (g+1) (i+1) 0) (B := sameAt 0 (z+1)) (List.mem_cons_self ..)
    exact (h.cons _).up.atEnd (i := i+1) (v := 0) (by omega) (by omega)
      (moreSame (List.mem_cons_of_mem _ eq)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def oldUnique (hi : i < n) (pos : belongsAt i y ∈ Γ)
    (unique : uniqueAt f i v ∈ Γ) (bad : (uniqueAt g i v).neg ∈ Γ) : Der n m Γ := by
  unfold uniqueAt at bad
  apply challenge bad
  refine cut (Relation.entry.fits (Nat.succ_lt_succ h.hf) (Nat.succ_lt_succ hi)
    (Nat.succ_pos n)) ?_ ?_
  · apply useUnique (f := f+1) (i := i+1) (u := 0) (v := v+1) (by omega)
      (List.mem_cons_of_mem _ (by rw [← renameUnique Nat.succ]; exact upTwo unique))
      (List.mem_cons_self ..)
    exact clash (List.mem_cons_self ..) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · exact (h.up.cons _).recover (i := i+1) (v := 0) (by omega) (by omega)
      (List.mem_cons_of_mem _ (Power.morePos pos)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)

def oldTotal (hi : i < n) (pos : belongsAt i y ∈ Γ) (bad : (totalAt g i).neg ∈ Γ) :
    Der n m Γ := by
  apply readSuccessor hi h.step
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  apply useTotal hi (tail h.old) (List.mem_cons_self ..)
  apply openBoth (A := entry (f+1) (i+1) 0) (B := uniqueAt (f+1) (i+1) 0) (List.mem_cons_self ..)
  apply denyTotal (v := 0) (f := g+1) (i := i+1) (by omega)
    (tail (shiftDeny (renameTotal Nat.succ ..) (List.mem_cons_of_mem _ (tail bad))))
  · exact keepEntry (Nat.succ_lt_succ h.hg)
      (List.mem_cons_of_mem _ (((h.cons _).cons _).cons _).up.adj)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact ((((h.cons _).cons _).cons _).up.cons _).oldUnique (i := i+1) (v := 0)
      (by omega) (List.mem_cons_of_mem _ (Power.morePos (List.mem_cons_of_mem _ (tail pos))))
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def functionality (bad : (functional g y).neg ∈ Γ) : Der n m Γ := by
  unfold functional at bad
  apply challenge bad
  apply casesOr (A := belongsAt 0 (y+1)) (B := sameAt 0 (y+1)) (List.mem_cons_self ..)
  · exact (h.up.cons _).oldTotal (i := 0) (by omega) (List.mem_cons_self ..)
      (tail (List.mem_cons_self ..))
  · exact (h.up.cons _).lastTotal (i := 0) (by omega) (List.mem_cons_self ..)
      (tail (List.mem_cons_self ..))

end Extension
end TimeTravelZF.Aux.Trace
