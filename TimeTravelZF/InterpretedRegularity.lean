import TimeTravelZF.InterpretedSeparation

/-! Apply raw Regularity to the interpreted members inside a transitive
envelope. A common interpreted member supplies an actual member of the
chosen minimal object, and this representative is still in the envelope. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Foundation
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

def screen (s v a : Nat) :=
  all ((mem 0 (s+1)).iff (conj (mem 0 (v+1)) (belongsAt 0 (a+1))))
def overlap (a y : Nat) := ex (conj (belongsAt 0 (a+1)) (belongsAt 0 (y+1)))
def least (a : Nat) := ex (conj (belongsAt 0 (a+1)) (overlap (a+1) 0).neg)

variable {n m x y s a v : Nat} {Γ : Ctx}

theorem liftScreen (s v a : Nat) : (screen s v a).lift = screen (s+1) (v+1) (a+1) := by
  simp only [screen, lift, all, F.iff, imp, rename, renameBelongs]
  rfl

theorem liftLeast (a : Nat) : (least a).neg.lift = (least (a+1)).neg := by
  simp only [least, overlap, lift, rename, renameBelongs]
  rfl

theorem moreScreen {B C : F} (h : screen s v a ∈ Γ) :
    screen (s+1) (v+1) (a+1) ∈ B :: C :: Γ.map lift := by
  rw [← liftScreen]
  exact upTwo h

def read (hx : x < n) (h : screen s v a ∈ Γ)
    (next : Der n m ((mem x s).iff (conj (mem x v) (belongsAt x a)) :: Γ)) : Der n m Γ := by
  unfold screen at h
  apply useAll hx h
  simp only [inst, F.iff, imp, rename, renameBelongs, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def put (hx : x < n) (h : screen s v a ∈ Γ) (outer : mem x v ∈ Γ)
    (pos : belongsAt x a ∈ Γ) (bad : (mem x s).neg ∈ Γ) : Der n m Γ := by
  apply read hx h
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem x v) (by simp [outer]) (List.mem_cons_self ..)
    · exact clash (A := belongsAt x a) (by simp [pos]) (List.mem_cons_self ..)
  · exact clash (A := (mem x s).neg) (by simp [bad]) (List.mem_cons_self ..)

def withMinimal (hx : x < n) (hs : s < n) (raw : mem x s ∈ Γ)
    (next : Der (n+1) m (mem 0 (s+1) :: (rawOverlap (s+1) 0).neg :: Γ.map lift)) :
    Der n m Γ := by
  have fit : (minimal s).Fits n m := by
    simp only [minimal, rawOverlap, Fits, obj, num]
    omega
  refine cut fit ?_ (regular hx hs (List.mem_cons_of_mem _ raw) (List.mem_cons_self ..))
  apply openBoth (A := mem 0 (s+1)) (B := (rawOverlap (s+1) 0).neg) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx'
  simp only [List.map_cons, List.mem_cons] at hx' ⊢
  exact hx'.imp_right (fun q => q.imp_right Or.inr)

private def conflict (hy : y < n) (hv : v < n) (ha : a < n) (h : screen s v a ∈ Γ)
    (closed : closedUnderMembers v ∈ Γ) (outer : mem y v ∈ Γ)
    (disjoint : (rawOverlap s y).neg ∈ Γ) (yes : overlap a y ∈ Γ) : Der n m Γ := by
  unfold overlap at yes
  apply openBoth yes
  apply openBelongs (i := 0) (j := y+1) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply instanceAt (A := conj (mem 0 (s+3)) (mem 0 (y+3))) (Nat.succ_pos _)
    (upTwo (upTwo disjoint))
  apply split (A := mem 0 (s+2)) (B := mem 0 (y+2)) (List.mem_cons_self ..)
  · apply assertMem (i := 0) (j := v+2) (by omega) (by omega)
    · exact inside (i := y+2) (u := 0) (v := v+2) (by omega) (by omega)
        (List.mem_cons_of_mem _ (tail (upTwo (upTwo closed))))
        (List.mem_cons_of_mem _ (tail (upTwo (upTwo outer))))
        (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
    apply assertBelongs (i := 0) (j := a+2) (by omega) (by omega)
    · apply assertSame (a := 0) (b := 1) (by omega) (by omega)
      · exact sameSymm (a := 1) (b := 0) (by omega) (by omega)
          (tail (tail (tail (List.mem_cons_self ..)))) (List.mem_cons_self ..)
      exact transportLeft (k := 0) (i := 1) (j := a+2) (by omega) (by omega)
        (List.mem_cons_self ..)
        (List.mem_cons_of_mem _ (tail (tail (Power.morePos (List.mem_cons_self ..)))))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact put (x := 0) (s := s+2) (v := v+2) (a := a+2) (by omega)
      (tail (tail (moreScreen (moreScreen h)))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
  · exact clash (A := mem 0 (y+2)) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

private def promote (hy : y < n) (hv : v < n) (ha : a < n)
    (h : screen s v a ∈ Γ) (closed : closedUnderMembers v ∈ Γ) (member : mem y s ∈ Γ)
    (disjoint : (rawOverlap s y).neg ∈ Γ) (bad : (least a).neg ∈ Γ) : Der n m Γ := by
  apply read hy h
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ member)
  apply unpack (List.mem_cons_self ..)
  unfold least at bad
  apply instanceAt hy (tail (tail bad))
  have e : (conj (belongsAt 0 (a+1)) (overlap (a+1) 0).neg).inst y =
      conj (belongsAt y a) (overlap a y).neg := by
    simp only [inst, overlap, rename, renameBelongs]
    rfl
  rw [e]
  apply split (List.mem_cons_self ..)
  · exact clash (A := belongsAt y a) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
      (List.mem_cons_self ..)
  · apply doubleNeg (List.mem_cons_self ..)
    exact conflict (s := s) hy hv ha (by simp [h]) (by simp [closed])
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (by simp [disjoint])
      (List.mem_cons_self ..)

private def start (h : screen 0 1 3 ∈ Γ) (closed : closedUnderMembers 1 ∈ Γ)
    (outer : mem 2 1 ∈ Γ) (member : belongsAt 2 3 ∈ Γ)
    (bad : (least 3).neg ∈ Γ) : Der (n+4) 0 Γ := by
  apply assertMem (i := 2) (j := 0) (by omega) (by omega)
  · exact put (x := 2) (s := 0) (v := 1) (a := 3) (by omega)
      (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ outer)
      (List.mem_cons_of_mem _ member) (List.mem_cons_self ..)
  apply withMinimal (x := 2) (s := 0) (by omega) (by omega) (List.mem_cons_self ..)
  have deny := upMem bad
  rw [liftLeast] at deny
  exact promote (y := 0) (v := 2) (a := 4) (s := 1) (by omega) (by omega) (by omega)
    (moreScreen (List.mem_cons_of_mem _ h)) (upTwo (List.mem_cons_of_mem _ closed))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_of_mem _ deny))

private theorem screening :
    exactMembers (test 0 (ZF.ObjectTranslation.atom ZF.Bisimulation.belongs 0 3)) =
      screen 0 1 3 := by
  change all ((mem 0 1).iff ((conj (mem 0 1) (belongsAt 0 3)).rename (ZF.up Nat.succ))) = _
  rw [rename, renameBelongs]
  rfl

def regularity : AxiomProof .regularity := by
  intro n Γ bad
  unfold Target
  apply denyAll (A := (ex (belongsAt 0 1)).imp (least 0)) (mapped bad)
  apply denyImp (List.mem_cons_self ..)
  apply witness (A := belongsAt 0 1) (List.mem_cons_self ..)
  apply withEnvelope (i := 0) (j := 1) (by omega) (by omega)
  have sc := ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.belongs_scoped
    (show 0 < n+4 by omega) (show 3 < n+4 by omega)
  apply withSeparated (v := 0) (by omega) sc
  rw [screening]
  simp only [List.map_cons, liftBelongs, liftLeast]
  exact start (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (tail (List.mem_cons_self ..)))
    (tail (tail (tail (List.mem_cons_self ..))))

end TimeTravelZF.Aux.Foundation
