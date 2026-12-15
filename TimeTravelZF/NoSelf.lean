import TimeTravelZF.InterpretedInfinity

/-! An interpreted singleton inside a transitive envelope suffices to
exclude self-membership. This derivation allows free number variables. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Singleton
open F Der
open TimeTravelZF.Aux.Union (tail)

def law (s v a : Nat) :=
  all ((mem 0 (s+1)).iff (conj (mem 0 (v+1)) (sameAt 0 (a+1))))

variable {n m a s v x : Nat} {Γ : Ctx}

private theorem moveSame (σ : Nat → Nat) (x y : Nat) :
    (sameAt x y).rename σ = sameAt (σ x) (σ y) := by
  unfold sameAt
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]

theorem liftLaw (s v a : Nat) : (law s v a).lift = law (s+1) (v+1) (a+1) := by
  simp only [law, lift, all, F.iff, imp, rename, moveSame]
  rfl

theorem moreLaw {B C : F} (h : law s v a ∈ Γ) :
    law (s+1) (v+1) (a+1) ∈ B :: C :: Γ.map lift := by
  rw [← liftLaw]
  exact upTwo h

def read (hx : x < n) (h : law s v a ∈ Γ)
    (next : Der n m ((mem x s).iff (conj (mem x v) (sameAt x a)) :: Γ)) : Der n m Γ := by
  unfold law at h
  apply useAll hx h
  simp only [inst, F.iff, imp, rename, moveSame, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def put (hx : x < n) (h : law s v a ∈ Γ) (outer : mem x v ∈ Γ)
    (eq : sameAt x a ∈ Γ) (bad : (mem x s).neg ∈ Γ) : Der n m Γ := by
  apply read hx h
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem x v) (by simp [outer]) (List.mem_cons_self ..)
    · exact clash (A := sameAt x a) (by simp [eq]) (List.mem_cons_self ..)
  · exact clash (A := (mem x s).neg) (by simp [bad]) (List.mem_cons_self ..)

private def conflict (ha : a < n+3) (h : law 1 2 a ∈ Γ)
    (closed : closedUnderMembers 2 ∈ Γ) (outer : mem 0 2 ∈ Γ)
    (disjoint : (rawOverlap 1 0).neg ∈ Γ) (yes : belongsAt a 0 ∈ Γ) : Der (n+3) m Γ := by
  apply openBelongs yes
  apply instanceAt (A := conj (mem 0 3) (mem 0 2)) (Nat.succ_pos _) (upTwo disjoint)
  apply split (A := mem 0 2) (B := mem 0 1) (List.mem_cons_self ..)
  · apply assertMem (i := 0) (j := 3) (by omega) (by omega)
    · exact inside (i := 1) (u := 0) (v := 3) (by omega) (by omega)
        (List.mem_cons_of_mem _ (tail (upTwo closed)))
        (List.mem_cons_of_mem _ (tail (upTwo outer)))
        (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
    apply assertSame (a := 0) (b := a+1) (by omega) (by omega)
    · exact sameSymm (a := a+1) (b := 0) (by omega) (by omega)
        (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)
    exact put (x := 0) (s := 2) (v := 3) (a := a+1) (by omega)
      (tail (tail (moreLaw h))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
  · exact clash (A := mem 0 1) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

private def useMinimal (ha : a < n+3) (h : law 1 2 a ∈ Γ)
    (closed : closedUnderMembers 2 ∈ Γ) (memY : mem 0 1 ∈ Γ)
    (disjoint : (rawOverlap 1 0).neg ∈ Γ) (yes : belongsAt a a ∈ Γ) : Der (n+3) m Γ := by
  apply read (x := 0) (by omega) h
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ memY)
  apply unpack (List.mem_cons_self ..)
  apply assertBelongs ha (show 0 < n+3 by omega)
  · apply assertSame ha (show 0 < n+3 by omega)
    · exact sameSymm (by omega : 0 < n+3) ha (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
        (List.mem_cons_self ..)
    exact transportRight ha ha (show 0 < n+3 by omega) (List.mem_cons_self ..)
      (tail (tail (tail yes))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact conflict ha (by simp [h]) (by simp [closed])
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [disjoint]) (List.mem_cons_self ..)

private def start (ha : a < n+2) (h : law 0 1 a ∈ Γ)
    (closed : closedUnderMembers 1 ∈ Γ) (outer : mem a 1 ∈ Γ)
    (yes : belongsAt a a ∈ Γ) : Der (n+2) m Γ := by
  apply assertMem ha (show 0 < n+2 by omega)
  · apply assertSame ha ha (sameRefl ha (List.mem_cons_self ..))
    exact put ha (tail h) (tail outer) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply Foundation.withMinimal ha (show 0 < n+2 by omega) (List.mem_cons_self ..)
  exact useMinimal (a := a+1) (by omega) (moreLaw (List.mem_cons_of_mem _ h))
    (upTwo (List.mem_cons_of_mem _ closed)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Power.morePos (List.mem_cons_of_mem _ yes))

def noSelf (ha : a < n) (yes : belongsAt a a ∈ Γ) : Der n m Γ := by
  apply withEnvelope ha ha
  have sc := ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.same_scoped
    (show 0 < n+2 by omega) (show a+2 < n+2 by omega)
  apply withSeparated (v := 0) (by omega) sc
  have e : exactMembers (test 0 (ZF.ObjectTranslation.atom ZF.Bisimulation.same 0 (a+2))) =
      law 0 1 (a+2) := by
    change all ((mem 0 1).iff ((conj (mem 0 1) (sameAt 0 (a+2))).rename (ZF.up Nat.succ))) = _
    rw [rename, moveSame]
    rfl
  rw [e]
  have pos := upMem (upMem yes)
  rw [liftBelongs, liftBelongs] at pos
  simp only [List.map_cons]
  exact start (a := a+2) (by omega) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail pos))

end TimeTravelZF.Aux.Singleton

namespace TimeTravelZF.Aux.Rows
open F Der
open TimeTravelZF.Aux.Union (tail)

/-- Strictly ordered indices cannot represent equivalent objects. -/
def distinct {n m x y : Nat} {i j : Num} {Γ : Ctx}
    (hi : width i ≤ m) (hx : x < n) (hy : y < n)
    (l : row i x ∈ Γ) (r : row j y ∈ Γ) (small : lt i j ∈ Γ)
    (eq : sameAt x y ∈ Γ) : Der n m Γ := by
  apply assertBelongs hx hy
  · exact lowerMember hi hx hy (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r)
      (List.mem_cons_of_mem _ small) (List.mem_cons_self ..)
  apply assertSame hy hx
  · exact sameSymm hx hy (tail eq) (List.mem_cons_self ..)
  apply assertBelongs hx hx
  · exact transportRight hx hy hx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact Singleton.noSelf hx (List.mem_cons_self ..)

end TimeTravelZF.Aux.Rows
