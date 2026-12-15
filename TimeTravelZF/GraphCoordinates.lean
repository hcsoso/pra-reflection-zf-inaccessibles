import TimeTravelZF.GraphFunctionality

/-! The first coordinate belongs to both inner sets. The second belongs
to at least one. These facts determine both coordinates modulo interpreted
equality even when the two inner sets agree. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m u s a b : Nat} {Γ : Ctx}

def inspectPair (hu : u < n) (h : Relation.pair.test a b s ∈ Γ)
    (next : Der n m ((belongsAt u s).iff (Interpreted.eitherSame u a b) :: Γ)) :
    Der n m Γ := by
  change all ((belongsAt 0 (s+1)).iff (Interpreted.eitherSame 0 (a+1) (b+1))) ∈ Γ at h
  apply useAll hu h
  simp only [inst, F.iff, imp, Interpreted.eitherSame, rename, Agreement.renameBelongs,
    renameSameAt, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def splitPair (hu : u < n) (h : Relation.pair.test a b s ∈ Γ) (hs : belongsAt u s ∈ Γ)
    (l : Der n m (sameAt u a :: Γ)) (r : Der n m (sameAt u b :: Γ)) : Der n m Γ := by
  apply inspectPair hu h
  apply useIff (A := belongsAt u s) (B := Interpreted.eitherSame u a b)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ hs)
  apply casesOr (A := sameAt u a) (B := sameAt u b) (List.mem_cons_self ..)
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

def putPair (hu : u < n) (h : Relation.pair.test a b s ∈ Γ)
    (side : u = a ∨ u = b) (bad : (belongsAt u s).neg ∈ Γ) : Der n m Γ := by
  apply inspectPair hu h
  apply unpack (A := (belongsAt u s).imp (Interpreted.eitherSame u a b))
    (B := (Interpreted.eitherSame u a b).imp (belongsAt u s)) (List.mem_cons_self ..)
  apply split (A := Interpreted.eitherSame u a b) (B := (belongsAt u s).neg) (by simp [imp])
  · apply doubleNeg (A := (sameAt u a).neg.conj (sameAt u b).neg) (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    exact sameRefl hu (by rcases side with rfl | rfl <;> simp)
  · exact clash (A := (belongsAt u s).neg) (by simp [bad]) (List.mem_cons_self ..)

structure Parts (n : Nat) (Γ : Ctx) (x y p s t : Nat) : Prop where
  hx : x < n
  hy : y < n
  hp : p < n
  hs : s < n
  ht : t < n
  single : Relation.pair.test x x s ∈ Γ
  both : Relation.pair.test x y t ∈ Γ
  outer : Relation.pair.test s t p ∈ Γ

variable {n m x y p s t a b c d u v : Nat} {Γ : Ctx}

theorem Parts.add (h : Parts n Γ x y p s t) (A : F) :
    Parts n (A :: Γ) x y p s t :=
  ⟨h.hx, h.hy, h.hp, h.hs, h.ht, List.mem_cons_of_mem _ h.single,
    List.mem_cons_of_mem _ h.both, List.mem_cons_of_mem _ h.outer⟩



private def commonIn (hx : x < n) (hs : s < n) (hu : u < n)
    (h : Relation.pair.test x y s ∈ Γ) (e : sameAt u s ∈ Γ) (bad : (belongsAt x u).neg ∈ Γ) :
    Der n m Γ := by
  apply assertBelongs hx hs (putPair hx (List.mem_cons_of_mem _ h) (Or.inl rfl) (List.mem_cons_self ..))
  apply assertSame hs hu
  · exact sameSymm hu hs (tail e) (List.mem_cons_self ..)
  exact transportRight hx hs hu (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail bad)

private def commonMember (h : Parts n Γ x y p s t) (hu : u < n)
    (member : belongsAt u p ∈ Γ) (bad : (belongsAt x u).neg ∈ Γ) : Der n m Γ := by
  apply splitPair hu h.outer member
  · exact commonIn h.hx h.hs hu (List.mem_cons_of_mem _ h.single) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ bad)
  · exact commonIn h.hx h.ht hu (List.mem_cons_of_mem _ h.both) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ bad)

def identifyFirst (h : Parts n Γ x y p s t) (g : Parts n Γ a b p c d)
    (bad : (sameAt x a).neg ∈ Γ) : Der n m Γ := by
  apply assertBelongs g.hs h.hp (putPair g.hs (List.mem_cons_of_mem _ g.outer)
    (Or.inl rfl) (List.mem_cons_self ..))
  apply assertBelongs h.hx g.hs
  · exact commonMember ((h.add _).add _) g.hs (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  apply splitPair h.hx ((g.add _).add _).single (List.mem_cons_self ..)
  · exact clash (A := sameAt x a) (List.mem_cons_self ..) (by simp [bad])
  · exact clash (A := sameAt x a) (List.mem_cons_self ..) (by simp [bad])

/-- Move the known member through equality of the two containers. -/
private def transport (hu : u < n) (hv : v < n) (hy : y < n)
    (e : sameAt u v ∈ Γ) (member : belongsAt y u ∈ Γ)
    (next : Der n m (belongsAt y v :: Γ)) : Der n m Γ := by
  refine assertBelongs hy hv ?_ next
  exact transportRight hy hu hv (List.mem_cons_of_mem _ e) (List.mem_cons_of_mem _ member)
    (List.mem_cons_self ..)

private def eitherMember (h : Parts n Γ x y p s t)
    (hu : u < n) (hy : v < n) (outer : belongsAt u p ∈ Γ) (inner : belongsAt v u ∈ Γ)
    (left : Der n m (sameAt v x :: Γ)) (right : Der n m (sameAt v y :: Γ)) : Der n m Γ := by
  apply splitPair hu h.outer outer
  · apply transport hu h.hs hy (List.mem_cons_self ..) (List.mem_cons_of_mem _ inner)
    apply splitPair hy ((h.add _).add _).single (List.mem_cons_self ..)
    all_goals
      refine keep ?_ left
      intro X hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact List.mem_cons_self ..
      · simp [old]
  · apply transport hu h.ht hy (List.mem_cons_self ..) (List.mem_cons_of_mem _ inner)
    apply splitPair hy ((h.add _).add _).both (List.mem_cons_self ..)
    · refine keep ?_ left
      intro X hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact List.mem_cons_self ..
      · simp [old]
    · refine keep ?_ right
      intro X hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact List.mem_cons_self ..
      · simp [old]

private def compareSecond (h : Parts n Γ x y p s t) (g : Parts n Γ a b p c d)
    (left : Der n m (sameAt y a :: Γ)) (right : Der n m (sameAt y b :: Γ)) : Der n m Γ := by
  apply assertBelongs h.ht h.hp (putPair h.ht (List.mem_cons_of_mem _ h.outer)
    (Or.inr rfl) (List.mem_cons_self ..))
  apply assertBelongs h.hy h.ht (putPair h.hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.both))
    (Or.inr rfl) (List.mem_cons_self ..))
  apply eitherMember ((g.add _).add _) h.ht h.hy (by simp) (List.mem_cons_self ..)
  · refine keep ?_ left
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]
  · refine keep ?_ right
    intro X hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact List.mem_cons_self ..
    · simp [old]

def identifySecond (h : Parts n Γ x y p s t) (g : Parts n Γ a b p c d)
    (bad : (sameAt y b).neg ∈ Γ) : Der n m Γ := by
  apply assertSame h.hx g.hx (identifyFirst (h.add _) (g.add _) (List.mem_cons_self ..))
  apply compareSecond (h.add _) (g.add _)
  · apply compareSecond ((g.add _).add _) ((h.add _).add _)
    · apply assertSame h.hy h.hx
      · exact sameJoin h.hy g.hx h.hx (tail (List.mem_cons_self ..))
          (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
      exact sameJoin h.hy h.hx g.hy (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [bad])
    · exact sameSymm g.hy h.hy (List.mem_cons_self ..) (by simp [bad])
  · exact clash (A := sameAt y b) (List.mem_cons_self ..) (by simp [bad])

/-- Each opening adds the inner singleton then the inner pair. -/
def opened (x y p : Nat) (Γ : Ctx) : Ctx :=
  Relation.pair.test (x+2) (x+2) 1 :: Relation.pair.test (x+2) (y+2) 0 :: Relation.pair.test 1 0 (p+2) ::
    (Γ.map lift).map lift

def inspectOrdered (h : Relation.ordered.test x y p ∈ Γ)
    (next : Der (n+2) m (opened x y p Γ)) : Der n m Γ := by
  let A := Relation.pair.test (x+2) (x+2) 1
  let B := Relation.pair.test (x+2) (y+2) 0
  let C := Relation.pair.test 1 0 (p+2)
  apply witness (A := ex (conj A (conj B C))) h
  apply witness (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply unpack (A := B) (B := C) (by simp)
  refine keep ?_ next
  intro X hx
  change X ∈ A :: B :: C :: _ at hx
  simp only [List.mem_cons, List.map_cons] at hx ⊢
  rcases hx with rfl | rfl | rfl | old <;> simp_all only [or_true, true_or, eq_self]

private theorem openedFields (hx : x < n) (hy : y < n) (hp : p < n) (Γ : Ctx) :
    Parts (n+2) (opened x y p Γ) (x+2) (y+2) (p+2) 1 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by simp [opened],
    by simp [opened], by simp [opened]⟩

private theorem shifted {A : F} (h : A ∈ Γ) :
    A.lift.lift ∈ opened x y p Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) h))))

private theorem shiftPair {R : Relation} (h : R.test x y p ∈ Γ) :
    R.test (x+2) (y+2) (p+2) ∈ opened a b u Γ := by
  rw [← Relation.liftTest, ← Relation.liftTest]
  exact shifted h

private theorem shiftBad (h : (sameAt x y).neg ∈ Γ) :
    (sameAt (x+2) (y+2)).neg ∈ opened a b u Γ := by
  rw [← liftSame, ← liftSame]
  exact shifted h

private theorem older (h : Parts n Γ x y p s t) :
    Parts (n+2) (opened a b u Γ) (x+2) (y+2) (p+2) (s+2) (t+2) :=
  ⟨Nat.add_lt_add_right h.hx 2, Nat.add_lt_add_right h.hy 2, Nat.add_lt_add_right h.hp 2,
    Nat.add_lt_add_right h.hs 2, Nat.add_lt_add_right h.ht 2, shiftPair h.single,
    shiftPair h.both, shiftPair h.outer⟩

/-- Both equalities are available to the continuation at the original depth. -/
def identify (hx : x < n) (hy : y < n) (ha : a < n) (hb : b < n) (hp : p < n)
    (h : Relation.ordered.test x y p ∈ Γ) (g : Relation.ordered.test a b p ∈ Γ)
    (next : Der n m (sameAt y b :: sameAt x a :: Γ)) : Der n m Γ := by
  have liftBoth {Δ : Ctx} (_h₁ : Relation.ordered.test x y p ∈ Δ) (h₂ : Relation.ordered.test a b p ∈ Δ) :
      Relation.ordered.test (a+2) (b+2) (p+2) ∈ opened x y p Δ := shiftPair h₂
  apply assertSame hx ha
  · apply inspectOrdered (List.mem_cons_of_mem _ h)
    apply inspectOrdered (liftBoth (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ g))
    exact identifyFirst (older (openedFields hx hy hp _))
      (openedFields (Nat.add_lt_add_right ha 2) (Nat.add_lt_add_right hb 2)
        (Nat.add_lt_add_right hp 2) _) (shiftBad (shiftBad (List.mem_cons_self ..)))
  refine assertSame hy hb ?_ next
  apply inspectOrdered (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  apply inspectOrdered (liftBoth (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ g)))
  exact identifySecond (older (openedFields hx hy hp _))
    (openedFields (Nat.add_lt_add_right ha 2) (Nat.add_lt_add_right hb 2)
      (Nat.add_lt_add_right hp 2) _) (shiftBad (shiftBad (List.mem_cons_self ..)))

end TimeTravelZF.Aux.Trace
