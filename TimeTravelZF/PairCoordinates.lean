import TimeTravelZF.PairRules

/-! Recover the two coordinates of a raw ordered pair. The two inner
objects may coincide, and neither is identified by extensionality. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

structure Components (n : Nat) (Γ : Ctx) (x y p s t : Nat) : Prop where
  hx : x < n
  hy : y < n
  hp : p < n
  hs : s < n
  ht : t < n
  single : pairAt x x s ∈ Γ
  both : pairAt x y t ∈ Γ
  outer : pairAt s t p ∈ Γ

variable {n m x y p s t a b c d u v : Nat} {Γ : Ctx}

theorem Components.add (h : Components n Γ x y p s t) (A : F) :
    Components n (A :: Γ) x y p s t :=
  ⟨h.hx, h.hy, h.hp, h.hs, h.ht, List.mem_cons_of_mem _ h.single,
    List.mem_cons_of_mem _ h.both, List.mem_cons_of_mem _ h.outer⟩

namespace Der

private def commonIn (hx : x < n) (hs : s < n)
    (h : pairAt x y s ∈ Γ) (e : eq u s ∈ Γ) (bad : (mem x u).neg ∈ Γ) :
    Der n m Γ := by
  apply assertMem hx hs (pairPut hx (List.mem_cons_of_mem _ h) (Or.inl rfl) (List.mem_cons_self ..))
  exact eqContainer (List.mem_cons_of_mem _ e) (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)

private def commonMember (h : Components n Γ x y p s t) (hu : u < n)
    (member : mem u p ∈ Γ) (bad : (mem x u).neg ∈ Γ) : Der n m Γ := by
  apply pairCases hu h.outer member
  · exact commonIn h.hx h.hs (List.mem_cons_of_mem _ h.single) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ bad)
  · exact commonIn h.hx h.ht (List.mem_cons_of_mem _ h.both) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ bad)

def firstCoord (h : Components n Γ x y p s t) (g : Components n Γ a b p c d)
    (bad : (eq x a).neg ∈ Γ) : Der n m Γ := by
  apply assertMem g.hs h.hp (pairPut g.hs (List.mem_cons_of_mem _ g.outer)
    (Or.inl rfl) (List.mem_cons_self ..))
  apply assertMem h.hx g.hs
  · exact commonMember ((h.add _).add _) g.hs (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  apply pairCases h.hx ((g.add _).add _).single (List.mem_cons_self ..)
  · exact clash (A := eq x a) (List.mem_cons_self ..) (by simp [bad])
  · exact clash (A := eq x a) (List.mem_cons_self ..) (by simp [bad])

/-- Move the known member through equality of the two containers. -/
private def transport (hu : u < n) (hv : v < n) (hy : y < n)
    (e : eq u v ∈ Γ) (member : mem y u ∈ Γ)
    (next : Der n m (mem y v :: Γ)) : Der n m Γ := by
  refine assertMem hy hv ?_ next
  apply assertEq hv hu
  · exact symmEq hu (by simp [e]) (List.mem_cons_self ..)
  exact eqContainer (a := y) (List.mem_cons_self ..) (by simp [member]) (by simp)

private def eitherMember (h : Components n Γ x y p s t)
    (hu : u < n) (hy : v < n) (outer : mem u p ∈ Γ) (inner : mem v u ∈ Γ)
    (left : Der n m (eq v x :: Γ)) (right : Der n m (eq v y :: Γ)) : Der n m Γ := by
  apply pairCases hu h.outer outer
  · apply transport hu h.hs hy (List.mem_cons_self ..) (List.mem_cons_of_mem _ inner)
    apply pairCases hy ((h.add _).add _).single (List.mem_cons_self ..)
    all_goals
      refine keep ?_ left
      intro X hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact List.mem_cons_self ..
      · simp [old]
  · apply transport hu h.ht hy (List.mem_cons_self ..) (List.mem_cons_of_mem _ inner)
    apply pairCases hy ((h.add _).add _).both (List.mem_cons_self ..)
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

private def compareSecond (h : Components n Γ x y p s t) (g : Components n Γ a b p c d)
    (left : Der n m (eq y a :: Γ)) (right : Der n m (eq y b :: Γ)) : Der n m Γ := by
  apply assertMem h.ht h.hp (pairPut h.ht (List.mem_cons_of_mem _ h.outer)
    (Or.inr rfl) (List.mem_cons_self ..))
  apply assertMem h.hy h.ht (pairPut h.hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.both))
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

def secondCoord (h : Components n Γ x y p s t) (g : Components n Γ a b p c d)
    (bad : (eq y b).neg ∈ Γ) : Der n m Γ := by
  apply assertEq h.hx g.hx (firstCoord (h.add _) (g.add _) (List.mem_cons_self ..))
  apply compareSecond (h.add _) (g.add _)
  · apply compareSecond ((g.add _).add _) ((h.add _).add _)
    · apply assertEq h.hx g.hy (symmEq (j := x) g.hy (by simp) (List.mem_cons_self ..))
      apply assertEq g.hx g.hy (eqCoord (i := x) (j := a) (k := b)
        (by simp) (by simp) (List.mem_cons_self ..))
      apply assertEq g.hx h.hy (symmEq (j := a) h.hy (by simp) (List.mem_cons_self ..))
      exact eqCoord (i := a) (j := y) (k := b) (by simp) (by simp) (by simp [bad])
    · exact symmEq (j := y) g.hy (List.mem_cons_self ..) (by simp [bad])
  · exact clash (A := eq y b) (List.mem_cons_self ..) (by simp [bad])

/-- Each opening adds the inner singleton then the inner pair. -/
def opened (x y p : Nat) (Γ : Ctx) : Ctx :=
  pairAt (x+2) (x+2) 1 :: pairAt (x+2) (y+2) 0 :: pairAt 1 0 (p+2) ::
    (Γ.map lift).map lift

def openOrdered (h : orderedAt x y p ∈ Γ)
    (next : Der (n+2) m (opened x y p Γ)) : Der n m Γ := by
  let A := pairAt (x+2) (x+2) 1
  let B := pairAt (x+2) (y+2) 0
  let C := pairAt 1 0 (p+2)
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
    Components (n+2) (opened x y p Γ) (x+2) (y+2) (p+2) 1 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by simp [opened],
    by simp [opened], by simp [opened]⟩

private theorem shifted {A : F} (h : A ∈ Γ) :
    A.lift.lift ∈ opened x y p Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) h))))

private theorem older (h : Components n Γ x y p s t) :
    Components (n+2) (opened a b u Γ) (x+2) (y+2) (p+2) (s+2) (t+2) :=
  ⟨Nat.add_lt_add_right h.hx 2, Nat.add_lt_add_right h.hy 2, Nat.add_lt_add_right h.hp 2,
    Nat.add_lt_add_right h.hs 2, Nat.add_lt_add_right h.ht 2, shifted h.single,
    shifted h.both, shifted h.outer⟩

/-- Both equalities are available to the continuation at the original depth. -/
def coordinates (hx : x < n) (hy : y < n) (ha : a < n) (hb : b < n) (hp : p < n)
    (h : orderedAt x y p ∈ Γ) (g : orderedAt a b p ∈ Γ)
    (next : Der n m (eq y b :: eq x a :: Γ)) : Der n m Γ := by
  have liftBoth {Δ : Ctx} (_h₁ : orderedAt x y p ∈ Δ) (h₂ : orderedAt a b p ∈ Δ) :
      orderedAt (a+2) (b+2) (p+2) ∈ opened x y p Δ := shifted h₂
  apply assertEq hx ha
  · apply openOrdered (List.mem_cons_of_mem _ h)
    apply openOrdered (liftBoth (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ g))
    exact firstCoord (older (openedFields hx hy hp _))
      (openedFields (Nat.add_lt_add_right ha 2) (Nat.add_lt_add_right hb 2)
        (Nat.add_lt_add_right hp 2) _) (shifted (shifted (List.mem_cons_self ..)))
  refine assertEq hy hb ?_ next
  apply openOrdered (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  apply openOrdered (liftBoth (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ g)))
  exact secondCoord (older (openedFields hx hy hp _))
    (openedFields (Nat.add_lt_add_right ha 2) (Nat.add_lt_add_right hb 2)
      (Nat.add_lt_add_right hp 2) _) (shifted (shifted (List.mem_cons_self ..)))

end Der
end TimeTravelZF.Aux
