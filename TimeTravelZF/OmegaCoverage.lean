import TimeTravelZF.InductiveRows

/-! Every witness to the least inductive set has exactly the interpreted
representatives as members. The bank used to find a label may be a
different object from the witness. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

def hasIndex (x : Nat) := exN (represents (.var 0) x)

variable {n m x b w : Nat} {i : Num} {Γ : Ctx}

theorem renameInductive (σ : Nat → Nat) (w : Nat) :
    (inductiveSet w).rename σ = inductiveSet (σ w) := by
  simp only [inductiveSet, containsEmpty, closed, hasNext, successor, alternative,
    all, F.iff, imp, rename, renameBelongs, renameSameAt]
  rfl

theorem renameLeast (σ : Nat → Nat) (w : Nat) :
    (leastInductive w).rename σ = leastInductive (σ w) := by
  simp only [leastInductive, all, imp, rename, renameBelongs, renameInductive]
  rfl

theorem liftIndex (x : Nat) : (hasIndex x).neg.lift = (hasIndex (x+1)).neg := by
  simp only [hasIndex, lift, rename, renameRep]

def withBank (next : Der (n+1) m (bank 0 :: Γ.map lift)) : Der n m Γ := by
  refine cut (A := banks) ⟨Nat.zero_le _, Nat.zero_le _⟩ ?_ (bankExists (List.mem_cons_self ..))
  apply witness (A := bank 0) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun q => List.mem_cons_of_mem _ q))

def includedIn (hx : x < n) (hb : b < n) (least : leastInductive w ∈ Γ)
    (ind : inductiveSet b ∈ Γ) (pos : belongsAt x w ∈ Γ) (bad : (belongsAt x b).neg ∈ Γ) :
    Der n m Γ := by
  unfold leastInductive at least
  apply unpack least
  apply useAll hb (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e : ((inductiveSet 0).imp (all ((belongsAt 0 (w+2)).imp (belongsAt 0 1)))).inst b =
      (inductiveSet b).imp (all ((belongsAt 0 (w+1)).imp (belongsAt 0 (b+1)))) := by
    simp only [inst, imp, all, rename, renameInductive, renameBelongs]
    rfl
  rw [e]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail ind))
  apply useAll hx (List.mem_cons_self ..)
  have f : ((belongsAt 0 (w+1)).imp (belongsAt 0 (b+1))).inst x =
      (belongsAt x w).imp (belongsAt x b) := by
    simp only [inst, imp, rename, renameBelongs]
    rfl
  rw [f]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail pos)))
  exact clash (List.mem_cons_self ..) (tail (tail (tail bad)))

def representedMember (hi : width i ≤ m) (hx : x < n) (hw : w < n)
    (ind : inductiveSet w ∈ Γ) (r : represents i x ∈ Γ) (bad : (belongsAt x w).neg ∈ Γ) :
    Der n m Γ := by
  apply useRep r
  apply assertBelongs (i := 0) (j := w+1) (by omega) (by omega)
  · exact allRows (w := w+1) (x := 0) (by omega) (by omega) hi
      (List.mem_cons_of_mem _ (upInd ind)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  exact transportLeft (i := 0) (k := x+1) (j := w+1) (by omega) (by omega)
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (moreDenied bad))

def bankIndex (banked : bank b ∈ Γ) (pos : belongsAt x b ∈ Γ)
    (bad : (hasIndex x).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs pos
  apply withIndex (x := 0) (b := b+1) (by omega) (upTwo banked) (List.mem_cons_self ..)
  have deny := upMem bad
  rw [liftIndex] at deny
  have e : (hasIndex (x+1)).neg.liftN = (hasIndex (x+1)).neg := by
    simp only [hasIndex, liftN, substN, substRep]
    rfl
  have old := upN (tail (B := mem 0 (b+1)) (C := sameAt (x+1) 0) deny)
  rw [e] at old
  apply instanceN (A := represents (.var 0) (x+1)) (t := .var 0) (by simp [width])
    (List.mem_cons_of_mem _ old)
  rw [instN, substRep]
  exact giveRep (u := 0) (x := x+1) (i := .var 0) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (numberSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)

def memberIndex (hx : x < n) (least : leastInductive w ∈ Γ)
    (pos : belongsAt x w ∈ Γ) (bad : (hasIndex x).neg ∈ Γ) : Der n m Γ := by
  apply withBank
  have old := upMem least
  rw [lift, renameLeast] at old
  have deny := upMem bad
  rw [liftIndex] at deny
  apply assertBelongs (i := x+1) (j := 0) (by omega) (by omega)
  · refine cut (fitsInductive (show 0 < n+1 by omega)) ?_
      (isInductive (b := 0) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..))
    exact includedIn (x := x+1) (b := 0) (w := w+1) (by omega) (by omega)
      (List.mem_cons_of_mem _ (tail old)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (Power.morePos pos)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact bankIndex (b := 0) (x := x+1) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..) (tail deny)

def coverage (hx : x < n) (hw : w < n) (least : leastInductive w ∈ Γ)
    (bad : ((belongsAt x w).iff (hasIndex x)).neg ∈ Γ) : Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    exact memberIndex hx (w := w) (List.mem_cons_of_mem _ (tail least))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    apply unpack (A := inductiveSet w) (B := all ((inductiveSet 0).imp
      (all ((belongsAt 0 (w+2)).imp (belongsAt 0 1))))) (List.mem_cons_of_mem _ (tail least))
    apply witnessN (A := represents (.var 0) x) (tail (List.mem_cons_self ..))
    have e : (inductiveSet w).liftN = inductiveSet w :=
      substEmbed _ (ZF.Bisimulation.templates.translate (ZF.Omega.inductiveSet w))
    have f : (belongsAt x w).neg.liftN = (belongsAt x w).neg := congrArg F.neg (substEmbed _ _)
    simp only [List.map_cons, e, f]
    exact representedMember (i := .var 0) (by simp [width]) hx hw
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
      (tail (tail (List.mem_cons_self ..)))

def labelMember (hx : x < n) (least : leastInductive w ∈ Γ) (yes : belongsAt x w ∈ Γ)
    (next : Der n (m+1) (represents (.var 0) x :: Γ.map liftN)) : Der n m Γ := by
  have fit : (hasIndex x).Fits n m := by
    have h : (represents (.var 0) x).Fits n (m+1) := fitRep (by simp [width]) hx
    simp only [hasIndex, Fits, obj, num] at h ⊢
    omega
  refine cut fit ?_ (memberIndex hx (List.mem_cons_of_mem _ least)
    (List.mem_cons_of_mem _ yes) (List.mem_cons_self ..))
  apply witnessN (A := represents (.var 0) x) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))

def chooseRow (hi : width i ≤ m)
    (next : Der (n+1) m (row i 0 :: Γ.map lift)) : Der n m Γ := by
  have fit : (ex (row i 0)).Fits n m := by simp [Fits, num, obj, hi]
  apply cut fit
  · apply witness (List.mem_cons_self ..)
    refine keep ?_ next
    intro X h
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))
  · apply withBank
    apply withRow (b := 0) (by omega) hi (List.mem_cons_self ..)
    apply instanceAt (A := row i 0) (Nat.succ_pos _) (upTwo (List.mem_cons_of_mem _ (upMem
      (List.mem_cons_self ..))))
    exact clash (A := row i 0) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Rows
