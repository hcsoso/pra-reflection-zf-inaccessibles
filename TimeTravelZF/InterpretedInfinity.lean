import TimeTravelZF.BankSuccessor

/-! The bank itself witnesses translated Infinity. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

def hasNext (x b : Nat) := ex (conj (belongsAt 0 (b+1)) (successor 0 (x+1)))
def closed (b : Nat) := all ((belongsAt 0 (b+1)).imp (hasNext 0 (b+1)))
def inductiveSet (b : Nat) := conj (containsEmpty b) (closed b)

variable {n m x a b : Nat} {Γ : Ctx}

private theorem renameSame (σ : Nat → Nat) (i j : Nat) :
    (sameAt i j).rename σ = sameAt (σ i) (σ j) := by
  unfold sameAt
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]

theorem liftNext (x b : Nat) : (hasNext x b).neg.lift = (hasNext (x+1) (b+1)).neg := by
  simp only [hasNext, successor, alternative, lift, all, F.iff, imp, rename, renameBelongs, renameSame]
  rfl

theorem numberNext (x b : Nat) : (hasNext x b).neg.liftN = (hasNext x b).neg := by
  simp only [hasNext, successor, alternative, liftN, all, F.iff, imp, sameAt, belongsAt,
    substN, substEmbed]

def indexed (hx : x < n) (ha : a < n) (hb : b < n)
    (banked : bank b ∈ Γ) (r : row (.var 0) a ∈ Γ)
    (eq : sameAt x a ∈ Γ) (bad : (hasNext x b).neg ∈ Γ) : Der n (m+1) Γ := by
  apply withRow hb (i := .succ (.var 0)) (by simp [width]) banked
  have deny := upMem bad
  rw [liftNext] at deny
  unfold hasNext at deny
  apply instanceAt (Nat.succ_pos _) (tail deny)
  have e : (conj (belongsAt 0 (b+2)) (successor 0 (x+2))).inst 0 =
      conj (belongsAt 0 (b+1)) (successor 0 (x+1)) := by
    simp only [successor, alternative, inst, all, F.iff, imp, rename, renameBelongs, renameSame]
    rfl
  rw [e]
  apply split (List.mem_cons_self ..)
  · exact rawBelongs (i := 0) (j := b+1) (by omega) (tail (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  · exact successorLaw (i := .var 0) (a := a+1) (b := 0) (x := x+1)
      (by simp [width]) (by omega) (by omega) (by omega)
      (tail (upTwo r)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (tail (moreSame eq)) (List.mem_cons_self ..)

def nextMember (hx : x < n) (hb : b < n) (banked : bank b ∈ Γ)
    (yes : belongsAt x b ∈ Γ) (bad : (hasNext x b).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs yes
  apply withIndex (x := 0) (b := b+1) (by omega) (upTwo banked) (List.mem_cons_self ..)
  have deny := upMem bad
  rw [liftNext] at deny
  have old := upN (tail (B := mem 0 (b+1)) (C := sameAt (x+1) 0) deny)
  rw [numberNext] at old
  have eq : (sameAt (x+1) 0).liftN = sameAt (x+1) 0 := substEmbed _ _
  exact indexed (a := 0) (b := b+1) (x := x+1) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (upN (upTwo banked))) (List.mem_cons_self ..)
    (by rw [← eq]; exact List.mem_cons_of_mem _ (upN (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (List.mem_cons_of_mem _ old)

def isInductive (hb : b < n) (banked : bank b ∈ Γ) (bad : (inductiveSet b).neg ∈ Γ) :
    Der n m Γ := by
  unfold inductiveSet at bad
  apply split bad
  · exact empty hb (List.mem_cons_of_mem _ banked) (List.mem_cons_self ..)
  apply challenge (A := belongsAt 0 (b+1)) (B := hasNext 0 (b+1)) (List.mem_cons_self ..)
  exact nextMember (x := 0) (b := b+1) (by omega) (by omega)
    (upTwo (List.mem_cons_of_mem _ banked)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def infinity : AxiomProof .infinity := by
  intro n Γ bad
  unfold Target
  have deny : (ex (inductiveSet 0)).neg ∈ Γ.map embed := mapped bad
  refine cut (A := banks) ⟨Nat.zero_le _, Nat.zero_le _⟩ ?_ (bankExists (List.mem_cons_self ..))
  apply witness (A := bank 0) (List.mem_cons_self ..)
  apply instanceAt (A := (inductiveSet 0).rename (ZF.up Nat.succ)) (Nat.succ_pos _)
    (List.mem_cons_of_mem _ (upMem (List.mem_cons_of_mem _ deny)))
  rw [cancel]
  exact isInductive (b := 0) (by omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..)

end TimeTravelZF.Aux.Rows
