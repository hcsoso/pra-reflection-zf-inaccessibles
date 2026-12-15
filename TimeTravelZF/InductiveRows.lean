import TimeTravelZF.OrdinalConstructors

/-! Every inductive object contains the rows. The mixed induction test
includes the inductiveness assertion, so the step needs no ambient
assumptions, even the existence of a bank. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement ZF.Bisimulation
open TimeTravelZF.Aux.Union (tail)

def leastInductive (w : Nat) :=
  conj (inductiveSet w)
    (all ((inductiveSet 0).imp (all ((belongsAt 0 (w+2)).imp (belongsAt 0 1)))))

def missing (i : Num) (w : Nat) :=
  conj (inductiveSet w) (ex (conj (row i 0) (belongsAt 0 (w+1)).neg))

variable {n m w x : Nat} {i j : Num} {Γ : Ctx}

theorem translateLeast (w : Nat) :
    embed (templates.translate (ZF.Omega.leastInductive w)) = leastInductive w := rfl

theorem fitsLeast (hw : w < n) : (leastInductive w).Fits n m := by
  rw [← translateLeast]
  exact embed_fits (templates.preservesScope (ZF.Omega.scoped_leastInductive hw)) m

theorem fitsInductive (hw : w < n) : (inductiveSet w).Fits n m := by
  have h : (leastInductive w).Fits n m := fitsLeast hw
  simp only [leastInductive, Fits, obj, num, Nat.max_le] at h
  exact ⟨h.1.1,h.2.1⟩

theorem liftInductive (w : Nat) : (inductiveSet w).lift = inductiveSet (w+1) := by
  simp only [inductiveSet, containsEmpty, closed, hasNext, successor, alternative,
    lift, all, F.iff, imp, rename, renameBelongs, renameSameAt]
  rfl

theorem upInd {B C : F} (h : inductiveSet w ∈ Γ) :
    inductiveSet (w+1) ∈ B :: C :: Γ.map lift := by
  rw [← liftInductive]
  exact upTwo h

theorem fitsMissing (hi : width i ≤ m) (hw : w < n) : (missing i w).Fits n m := by
  have ind : (inductiveSet w).Fits n m := fitsInductive hw
  have e : (belongsAt 0 (w+1)).Fits (n+1) m := fitBelongs (by omega) (by omega)
  simp only [missing, Fits, obj, num] at ind e ⊢
  omega

theorem substMissing (σ : Nat → Num) (i : Num) (w : Nat) :
    (missing i w).substN σ = missing (subTerm σ i) w := by
  have e : (inductiveSet w).substN σ = inductiveSet w :=
    substEmbed σ (templates.translate (ZF.Omega.inductiveSet w))
  simp only [missing, substN, e, belongsAt, substEmbed]

theorem liftMissing (i : Num) (w : Nat) :
    (missing i w).neg.lift = (missing i (w+1)).neg := by
  have e := liftInductive w
  unfold lift at e
  simp only [missing, lift, rename, e, renameBelongs]
  rfl

theorem upMissing {B C : F} (h : (missing i w).neg ∈ Γ) :
    (missing i (w+1)).neg ∈ B :: C :: Γ.map lift := by
  rw [← liftMissing]
  exact upTwo h

def includeRow (hx : x < n) (ind : inductiveSet w ∈ Γ) (r : row i x ∈ Γ)
    (bad : (belongsAt x w).neg ∈ Γ) (ok : (missing i w).neg ∈ Γ) : Der n m Γ := by
  unfold missing at ok
  apply split ok
  · exact clash (List.mem_cons_of_mem _ ind) (List.mem_cons_self ..)
  apply instanceAt hx (List.mem_cons_self ..)
  simp only [inst, rename, renameBelongs, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := row i x) (by simp [r]) (List.mem_cons_self ..)
  · exact clash (A := (belongsAt x w).neg) (by simp [bad]) (List.mem_cons_self ..)

def withAbsent (h : missing i w ∈ Γ) (e : numEq i j ∈ Γ) (hj : width j ≤ m)
    (next : Der (n+1) m (row j 0 :: (belongsAt 0 (w+1)).neg :: inductiveSet (w+1) ::
      Γ.map lift)) : Der n m Γ := by
  unfold missing at h
  apply unpack h
  apply openBoth (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.map_cons, liftInductive]
  refine cut (A := row j 0) ⟨Nat.succ_pos _, hj⟩ ?_ ?_
  · refine keep ?_ next
    intro X hx
    simp only [List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | rfl | old
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr old))))
  · exact rowEq (x := 0) (a := i) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (.hyp (List.mem_cons_of_mem _ (tail (tail (upMem e))))) (List.mem_cons_self ..)

private def base (e : numEq (.var 0) .zero ∈ Γ)
    (h : missing (.var 0) w ∈ Γ) : Der n (m+1) Γ := by
  apply withAbsent h e (Nat.zero_le _)
  apply unpack (A := containsEmpty (w+1)) (B := closed (w+1)) (tail (List.mem_cons_self ..))
  apply openBoth (A := belongsAt 0 (w+2)) (B := vacant 0) (List.mem_cons_self ..)
  have fit : (vacant 1).Fits (n+2) (m+1) :=
    embed_fits (templates.preservesScope (ZF.Omega.scoped_zero (by omega : 1 < n+2))) _
  refine cut fit ?_ (rowZero (x := 1)
    (List.mem_cons_of_mem _ (upTwo (tail (List.mem_cons_self ..)))) (List.mem_cons_self ..))
  apply assertSame (a := 1) (b := 0) (by omega) (by omega)
  · exact emptyUnique (x := 1) (y := 0) (by omega) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
  exact transportLeft (i := 0) (k := 1) (j := w+2) (by omega) (by omega) (List.mem_cons_self ..)
    (tail (List.mem_cons_self ..))
    (tail (moreDenied (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

def openSuccessor (hx : x < n) (ind : inductiveSet w ∈ Γ) (pos : belongsAt x w ∈ Γ)
    (next : Der (n+1) m (belongsAt 0 (w+1) :: successor 0 (x+1) :: Γ.map lift)) : Der n m Γ := by
  unfold inductiveSet at ind
  apply unpack ind
  apply useAll (A := (belongsAt 0 (w+1)).imp (hasNext 0 (w+1))) hx
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e : ((belongsAt 0 (w+1)).imp (hasNext 0 (w+1))).inst x =
      (belongsAt x w).imp (hasNext x w) := by
    simp only [hasNext, successor, alternative, inst, all, F.iff, imp, rename, renameBelongs, renameSameAt]
    rfl
  rw [e]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail pos))
  apply openBoth (A := belongsAt 0 (w+1)) (B := successor 0 (x+1)) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx'
  simp only [List.map_cons, List.mem_cons] at hx' ⊢
  rcases hx' with rfl | rfl | old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp [old]

private def step (hw : w < n) (e : numEq (.var 1) (.succ (.var 0)) ∈ Γ)
    (h : missing (.var 1) w ∈ Γ) (ih : (missing (.var 0) w).neg ∈ Γ) :
    Der n (m+2) Γ := by
  apply withAbsent h e (by simp [width])
  have fit : (lt (.var 0) (.succ (.var 0))).Fits (n+1) (m+2) := by
    simp [Fits, obj, num, width]
  refine cut fit ?_ (belowNext (i := .var 0) (by simp [width]) (List.mem_cons_self ..))
  apply withReply (x := 0) (i := .succ (.var 0)) (j := .var 0) (by omega) (by simp [width])
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  apply assertBelongs (i := 0) (j := w+2) (by omega) (by omega)
  · exact includeRow (x := 0) (w := w+2) (i := .var 0) (by omega)
      (List.mem_cons_of_mem _ (upInd (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))))
      (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (upMissing (tail (upMissing ih))))
  apply openSuccessor (x := 0) (w := w+2) (by omega)
    (List.mem_cons_of_mem _ (upInd (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))))
    (List.mem_cons_self ..)
  have fs : (successor 2 1).Fits (n+3) (m+2) :=
    embed_fits (templates.preservesScope
      (ZF.Omega.scoped_successor (by omega : 1 < n+3) (by omega : 2 < n+3))) _
  apply cut fs
  · apply assertSame (a := 2) (b := 0) (by omega) (by omega)
    · exact successorUnique (x := 2) (y := 0) (a := 1) (by omega) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
    exact transportLeft (i := 0) (k := 2) (j := w+3) (by omega) (by omega)
      (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
      (tail (moreDenied (List.mem_cons_of_mem _ (moreDenied (tail (List.mem_cons_self ..))))))
  · apply assertSame (a := 1) (b := 1) (by omega) (by omega)
    · exact sameRefl (i := 1) (by omega) (List.mem_cons_self ..)
    exact successorLaw (i := .var 0) (a := 1) (b := 2) (x := 1)
      (by simp [width]) (by omega) (by omega) (by omega)
      (tail (upTwo (tail (List.mem_cons_self ..))))
      (tail (upTwo (List.mem_cons_of_mem _ (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def allRows (hw : w < n) (hx : x < n) (hi : width i ≤ m) (ind : inductiveSet w ∈ Γ)
    (r : row i x ∈ Γ) (bad : (belongsAt x w).neg ∈ Γ) : Der n m Γ := by
  refine cut (fitsMissing hi hw) ?_ (includeRow hx (List.mem_cons_of_mem _ ind)
    (List.mem_cons_of_mem _ r) (List.mem_cons_of_mem _ bad) (List.mem_cons_self ..))
  apply byMinimum (P := missing (.var 0) w) (fitsMissing (by simp [width]) hw) hi
  · rw [instN, substMissing]
    exact List.mem_cons_self ..
  · exact fun e h => base e h
  · intro Δ e h ih
    rw [liftN, substMissing] at h
    rw [substMissing] at ih
    exact step hw e h ih

def leastBank (hw : w < n) (banked : bank w ∈ Γ)
    (bad : (leastInductive w).neg ∈ Γ) : Der n m Γ := by
  unfold leastInductive at bad
  apply split bad
  · exact isInductive hw (List.mem_cons_of_mem _ banked) (List.mem_cons_self ..)
  apply challenge (List.mem_cons_self ..)
  apply challenge (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply openBelongs (i := 0) (j := w+2) (List.mem_cons_self ..)
  apply withIndex (x := 0) (b := w+3) (by omega)
    (upTwo (upTwo (upTwo (List.mem_cons_of_mem _ banked)))) (List.mem_cons_self ..)
  apply assertBelongs (i := 0) (j := 2) (by omega) (by omega)
  · have e : (inductiveSet 2).liftN = inductiveSet 2 :=
      substEmbed _ (templates.translate (ZF.Omega.inductiveSet 2))
    exact allRows (w := 2) (x := 0) (i := .var 0) (by omega) (by omega) (by simp [width])
      (by rw [← e]; exact upN2 (upInd (upInd (List.mem_cons_self ..))))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact transportLeft (i := 0) (k := 1) (j := 2) (by omega) (by omega)
    (numberSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
    (numberDenied (moreDenied (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

end TimeTravelZF.Aux.Rows
