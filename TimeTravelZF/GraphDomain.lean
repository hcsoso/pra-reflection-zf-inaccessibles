import TimeTravelZF.GraphCoordinates

/-! A graph entry is witnessed by a member of the graph. Coverage may
supply another decomposition of this member. Coordinate uniqueness
ensures that the original index also lies in the specified domain. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f i j y v p z : Nat} {Γ : Ctx}

theorem fitIndex (hi : i < n) (hy : y < n) : (alternative i y).Fits n m := by
  have a : (belongsAt i y).Fits n m := fitBelongs hi hy
  have b : (sameAt i y).Fits n m := fitSame hi hy
  simp only [alternative, Fits, obj, num, Nat.max_le] at a b ⊢
  exact ⟨⟨a.1,b.1⟩,⟨a.2,b.2⟩⟩

theorem renameIndex (σ : Nat → Nat) (i y : Nat) :
    (alternative i y).rename σ = alternative (σ i) (σ y) := by
  simp only [alternative, rename, Agreement.renameBelongs, renameSameAt]

theorem liftIndex (i y : Nat) :
    (alternative i y).lift = alternative (i+1) (y+1) := renameIndex _ _ _

theorem liftCovered (f y : Nat) : (covered f y).lift = covered (f+1) (y+1) := by
  simp only [covered, lift, all, imp, rename, Agreement.renameBelongs, renameIndex,
    Relation.renameTest]
  rfl

def moveIndex (hi : i < n) (hj : j < n) (hy : y < n)
    (e : sameAt i j ∈ Γ) (pos : alternative j y ∈ Γ)
    (bad : (alternative i y).neg ∈ Γ) : Der n m Γ := by
  unfold alternative at bad pos
  apply doubleNeg bad
  apply unpack (List.mem_cons_self ..)
  apply casesOr (A := belongsAt j y) (B := sameAt j y) (List.mem_cons_of_mem _ (tail pos))
  · exact transportLeft hj hi (tail (tail e)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact sameTrans hi hj hy (tail (tail e)) (List.mem_cons_self ..) (tail (List.mem_cons_self ..))

def readCover (hp : p < n) (h : covered f y ∈ Γ) (yes : belongsAt p f ∈ Γ)
    (next : Der (n+2) m (alternative 1 (y+2) :: Relation.ordered.test 1 0 (p+2) ::
      (Γ.map lift).map lift)) : Der n m Γ := by
  unfold covered at h
  apply useAll hp h
  simp only [inst, imp, rename, Agreement.renameBelongs, renameIndex, Relation.renameTest,
    ZF.push_zero, ZF.push_succ, ZF.up_succ, ZF.up_zero, id_eq]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ yes)
  apply witness (List.mem_cons_self ..)
  apply openBoth (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hX
  simp only [List.map_cons, List.mem_cons] at hX ⊢
  rcases hX with rfl | rfl | hX
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX))))

def coveredIndex (hp : p < n) (hi : i < n) (hv : v < n) (hy : y < n)
    (h : covered f y ∈ Γ) (yes : belongsAt p f ∈ Γ) (pair : Relation.ordered.test i v p ∈ Γ)
    (bad : (alternative i y).neg ∈ Γ) : Der n m Γ := by
  apply readCover hp h yes
  have q := upMem (upMem pair)
  rw [Relation.liftTest, Relation.liftTest] at q
  apply identify (x := i+2) (y := v+2) (a := 1) (b := 0) (p := p+2)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (tail q) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact moveIndex (i := i+2) (j := 1) (y := y+2) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_self ..))
    (tail (tail (shiftDeny (liftIndex ..) (shiftDeny (liftIndex ..) bad))))

def openEntry (h : entry f i v ∈ Γ)
    (next : Der (n+1) m (belongsAt 0 (f+1) :: Relation.ordered.test (i+1) (v+1) 0 ::
      Γ.map lift)) : Der n m Γ :=
  openBoth h next

def entryIndex (hi : i < n) (hv : v < n) (hy : y < n)
    (h : graph f y ∈ Γ) (yes : entry f i v ∈ Γ) (bad : (alternative i y).neg ∈ Γ) :
    Der n m Γ := by
  unfold graph at h
  apply unpack h
  apply openEntry (tail yes)
  exact coveredIndex (p := 0) (i := i+1) (v := v+1) (y := y+1) (f := f+1)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [← liftCovered]; exact upTwo (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (shiftDeny (liftIndex ..) (tail bad)))

def oldEntry (hi : i < n) (hv : v < n) (hy : y < n)
    (h : graph f y ∈ Γ) (s : successor z y ∈ Γ) (yes : entry f i v ∈ Γ)
    (bad : (belongsAt i z).neg ∈ Γ) : Der n m Γ := by
  refine cut (fitIndex hi hy) ?_ (entryIndex hi hv hy (List.mem_cons_of_mem _ h)
    (List.mem_cons_of_mem _ yes) (List.mem_cons_self ..))
  apply readSuccessor hi (List.mem_cons_of_mem _ s)
  apply useReverse (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact clash (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail bad))

def freshIndex (hi : i < n) (hv : v < n) (hy : y < n) (hz : z < n)
    (h : graph f y ∈ Γ) (s : successor z y ∈ Γ) (yes : entry f i v ∈ Γ)
    (eq : sameAt i z ∈ Γ) : Der n m Γ := by
  apply assertBelongs hi hz
  · exact oldEntry hi hv hy (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ s)
      (List.mem_cons_of_mem _ yes) (List.mem_cons_self ..)
  apply assertBelongs hi hi
  · apply assertSame hz hi
    · exact sameSymm hi hz (List.mem_cons_of_mem _ (tail eq)) (List.mem_cons_self ..)
    exact transportRight hi hz hi (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact Singleton.noSelf hi (List.mem_cons_self ..)

end TimeTravelZF.Aux.Trace
