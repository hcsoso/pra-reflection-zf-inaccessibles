import TimeTravelZF.AtomTransfer

/-! An object witness in the least inductive set supplies a number.
Conversely a numerical witness supplies an object in that set. In both
orders of opening the old arguments undergo the same two shifts. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m k : Nat} {Γ : Ctx} {σ : Nat → Num} {A : Signed.Formula}

theorem leastShift (k : Nat) : (leastInductive k).lift = leastInductive (k+1) :=
  renameLeast ..

theorem leastNumberShift (k : Nat) : (leastInductive k).liftN = leastInductive k := by
  rw [← translateLeast, liftN, substEmbed]

theorem Inputs.bind {Δ : Ctx} (h : Inputs n m k 0 σ Γ)
    (rep : represents (.var 0) 0 ∈ Δ) (old : ∀ B ∈ Γ, B.lift.liftN ∈ Δ) :
    Inputs (n+1) (m+1) (k+1) 0 (under σ) Δ := by
  refine ⟨by have := h.bound; omega,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ i => exact widthNext _ (h.fits i (by omega))
  · intro i hi
    cases i with
    | zero => exact rep
    | succ i =>
      have a := old _ (h.arg i (by omega))
      rw [liftRep, liftN, substRep] at a
      exact a

theorem objectEx (k : Nat) (A : Signed.Formula) :
    object k (.ex A) = ex (conj (belongsAt 0 (k+1)) (object (k+1) A)) := rfl

theorem swapMaps (Γ : Ctx) : (Γ.map liftN).map lift = (Γ.map lift).map liftN := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    simp only [List.map_cons, ih]
    rw [show a.liftN.lift = a.lift.liftN from (commute a Nat.succ nextVar).symm]

def readBinder (least : leastInductive k ∈ Γ)
    (pos : object k (.ex A) ∈ Γ) (bad : (numeric σ (.ex A)).neg ∈ Γ)
    (next : Der (n+1) (m+1) (represents (.var 0) 0 :: object (k+1) A ::
      (numeric (under σ) A).neg :: (Γ.map lift).map liftN)) : Der n m Γ := by
  rw [objectEx] at pos
  apply openBoth pos
  apply labelMember (x := 0) (w := k+1) (by omega)
    (by rw [← leastShift]; exact upTwo least) (List.mem_cons_self ..)
  have deny := upMem bad
  simp only [lift, rename, fixNumeric] at deny
  apply instanceN (t := .var 0) (A := (numeric (under σ) A).substN (under nextVar))
    (by simp [width]) (List.mem_cons_of_mem _ (upN (tail deny)))
  rw [cancelN]
  simp only [List.map_cons, show (object (k+1) A).liftN = object (k+1) A from fixObject ..]
  refine keep ?_ next
  intro X h
  simp only [List.mem_cons] at h ⊢
  rcases h with rfl | rfl | rfl | old <;> simp_all only [eq_self, or_true, true_or]

def giveBinder (hk : k < n) (least : leastInductive k ∈ Γ)
    (pos : numeric σ (.ex A) ∈ Γ) (bad : (object k (.ex A)).neg ∈ Γ)
    (next : Der (n+1) (m+1) (represents (.var 0) 0 :: numeric (under σ) A ::
      (object (k+1) A).neg :: (Γ.map lift).map liftN)) : Der n m Γ := by
  apply witnessN (A := numeric (under σ) A) pos
  have deny := upN bad
  simp only [liftN, substN, fixObject] at deny
  rw [objectEx] at deny
  apply chooseFor (a := .var 0) (by simp [width]) (List.mem_cons_of_mem _ deny)
  simp only [List.map_cons, swapMaps, show (numeric (under σ) A).lift = numeric (under σ) A
    from fixNumeric ..]
  apply split (List.mem_cons_self ..)
  · have l := upN (upMem least)
    rw [leastShift, leastNumberShift] at l
    unfold leastInductive at l
    apply unpack (tail (tail l))
    exact representedMember (i := .var 0) (x := 0) (w := k+1)
      (by simp [width]) (by omega) (by omega) (List.mem_cons_self ..)
      (tail (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
  refine keep ?_ next
  intro X h
  simp only [List.mem_cons] at h ⊢
  rcases h with rfl | rfl | rfl | old <;> simp_all only [eq_self, or_true, true_or]

def existentialProof (p : FormulaProof A) : FormulaProof (.ex A) where
  read := by
    intro n m k Γ σ h ht hk least pos bad
    apply readBinder least pos bad
    have l := upN (upMem least)
    rw [leastShift, leastNumberShift] at l
    simp only [Signed.Formula.arity] at ht
    exact p.read (h.bind (List.mem_cons_self ..)
      (fun _ q => List.mem_cons_of_mem _ (tail (upN (upMem q))))) (by omega) (by omega)
      (List.mem_cons_of_mem _ (tail l)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_self ..))
  give := by
    intro n m k Γ σ h ht hk least pos bad
    apply giveBinder hk least pos bad
    have l := upN (upMem least)
    rw [leastShift, leastNumberShift] at l
    simp only [Signed.Formula.arity] at ht
    exact p.give (h.bind (List.mem_cons_self ..)
      (fun _ q => List.mem_cons_of_mem _ (tail (upN (upMem q))))) (by omega) (by omega)
      (List.mem_cons_of_mem _ (tail l)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail (List.mem_cons_self ..))

end TimeTravelZF.Aux.ArithTransfer
