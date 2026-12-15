import TimeTravelZF.RawUnion

/-! An interpreted union uses a raw union of representatives. A requested
middle object may be a different representative, so transport the inner
membership before opening it. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F Der Agreement

namespace Der
variable {n m i j u : Nat} {Γ : Ctx}

def fromWitness (hu : u < n) (member : mem u j ∈ Γ)
    (eq : sameAt i u ∈ Γ) (bad : (belongsAt i j).neg ∈ Γ) : Der n m Γ :=
  denyBelongs hu bad member (clash (List.mem_cons_of_mem _ eq) (List.mem_cons_self ..))

def assertBelongs (hi : i < n) (hj : j < n) (proof : Der n m ((belongsAt i j).neg :: Γ))
    (next : Der n m (belongsAt i j :: Γ)) : Der n m Γ :=
  cut (fitBelongs hi hj) next proof

def spec (R : Nat → Nat → F) (a : Nat) :=
  ex (all ((belongsAt 0 1).iff (R 0 (a+2))))

theorem moveSpec {R : Nat → Nat → F}
    (ren : ∀ σ i j, (R i j).rename σ = R (σ i) (σ j)) (a : Nat) :
    (spec R a).neg.lift = (spec R (a+1)).neg := by
  simp only [spec, lift, all, F.iff, imp, rename, renameBelongs, ren]
  rfl

def testSpec {R : Nat → Nat → F}
    (ren : ∀ σ i j, (R i j).rename σ = R (σ i) (σ j))
    (bad : (spec R 2).neg ∈ Γ)
    (next : Der (n+1+1) m (((belongsAt 0 1).iff (R 0 3)).neg :: Γ.map lift)) :
    Der (n+1) m Γ := by
  unfold spec at bad
  apply instanceAt (Nat.succ_pos _) bad
  have e : (all ((belongsAt 0 1).iff (R 0 4))).inst 0 =
      all ((belongsAt 0 1).iff (R 0 3)) := by
    simp only [inst, all, F.iff, imp, rename, renameBelongs, ren]
    rfl
  rw [e]
  apply denyAll (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

end Der
namespace Union
variable {n m x s a v : Nat} {Γ : Ctx}

def via (x a : Nat) := ex (conj (belongsAt 0 (a+1)) (belongsAt (x+1) 0))

theorem moveVia (σ : Nat → Nat) (i j : Nat) : (via i j).rename σ = via (σ i) (σ j) := by
  simp only [via, rename, renameBelongs]
  rfl

theorem raiseVia {A B : F} (h : (via x a).neg ∈ Γ) :
    (via (x+1) (a+1)).neg ∈ A :: B :: Γ.map lift := by
  rw [← moveVia Nat.succ]
  exact upTwo h

def forward (h : law s v a ∈ Γ) (yes : belongsAt x s ∈ Γ) (no : (via x a).neg ∈ Γ) :
    Der n m Γ := by
  apply openBelongs yes
  apply take (z := 0) (s := s+1) (v := v+1) (a := a+1) (Nat.succ_pos _)
    (upTwo h) (List.mem_cons_self ..)
  have e : (conj (belongsAt 0 (a+3)) (belongsAt (x+3) 0)).inst 0 =
      conj (belongsAt 0 (a+2)) (belongsAt (x+2) 0) := by
    simp only [inst, rename, renameBelongs]
    rfl
  apply instanceAt (A := conj (belongsAt 0 (a+3)) (belongsAt (x+3) 0))
    (Nat.succ_pos _) (raiseVia (raiseVia no))
  rw [e]
  apply split (List.mem_cons_self ..)
  · exact rawBelongs (i := 0) (j := a+2) (by omega)
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact fromWitness (i := x+2) (j := 0) (u := 1) (by omega)
      (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (tail (moreSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_self ..)

def backward (ha : a < n) (hv : v < n) (hs : s < n) (hx : x < n)
    (h : law s v a ∈ Γ) (closed : closedUnderMembers v ∈ Γ) (root : mem a v ∈ Γ)
    (yes : via x a ∈ Γ) (no : (belongsAt x s).neg ∈ Γ) : Der n m Γ := by
  unfold via at yes
  apply openBoth yes
  apply openBelongs (i := 0) (j := a+1) (List.mem_cons_self ..)
  apply assertBelongs (i := x+2) (j := 0) (by omega) (by omega)
  · exact transportRight (i := x+2) (j := 1) (l := 0) (by omega) (by omega) (by omega)
      (tail (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (by
        rw [← liftBelongs]
        exact upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_self ..)
  apply openBelongs (i := x+2) (j := 0) (List.mem_cons_self ..)
  apply assertMem (i := 0) (j := s+3) (by omega) (by omega)
  · exact put (z := 0) (y := 1) (a := a+3) (v := v+3) (s := s+3)
      (by omega) (by omega) (by omega) (by omega)
      (List.mem_cons_of_mem _ (upTwo (List.mem_cons_of_mem _ (upTwo (upTwo h)))))
      (List.mem_cons_of_mem _ (upTwo (List.mem_cons_of_mem _ (upTwo (upTwo closed)))))
      (List.mem_cons_of_mem _ (upTwo (List.mem_cons_of_mem _ (upTwo (upTwo root)))))
      (List.mem_cons_of_mem _ (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact fromWitness (i := x+3) (j := s+3) (u := 0) (by omega) (List.mem_cons_self ..)
    (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (moreDenied (List.mem_cons_of_mem _ (moreDenied (moreDenied no)))))

def union (bad : (embed (ZF.Bisimulation.templates.translate ZF.union)).neg ∈ Γ) :
    Der n m Γ := by
  apply denyAll (A := spec via 0) bad
  apply choose (a := 0) (Nat.succ_pos _)
  simp only [List.map_cons, moveSpec moveVia]
  apply testSpec moveVia (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact forward (s := 1) (v := 2) (a := 3) (x := 0) (tail (tail (List.mem_cons_self ..)))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact backward (s := 1) (v := 2) (a := 3) (x := 0) (by omega) (by omega)
      (by omega) (by omega) (tail (tail (List.mem_cons_self ..)))
      (tail (tail (tail (List.mem_cons_self ..))))
      (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end Union
end TimeTravelZF.Aux
