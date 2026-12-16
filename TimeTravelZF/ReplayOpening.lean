import TimeTravelZF.ReplayWitness

/-! Scope at the cuts introduced for negative existential rules. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open F

variable {n m k : Nat} {A : F} {Γ : Ctx}

def Scoped (n m : Nat) (Γ : Ctx) := ∀ B ∈ Γ, B.Fits n m

theorem Scoped.cons (h : Scoped n m Γ) (a : A.Fits n m) : Scoped n m (A :: Γ) := by
  intro B mem
  rcases List.mem_cons.mp mem with rfl | e
  · exact a
  · exact h _ e

theorem Scoped.liftObj (h : Scoped n m Γ) : Scoped (n+1) m (Γ.map F.lift) := by
  intro B mem
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp mem
  have := h D hd
  have sh := objShift D Nat.succ (fun _ => Nat.le_refl _)
  unfold Fits at this ⊢
  unfold F.lift
  omega

theorem Scoped.liftNum (h : Scoped n m Γ) : Scoped n (m+1) (Γ.map F.liftN) := by
  intro B mem
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp mem
  have := h D hd
  have sh := numShift D nextVar (fun _ => Nat.le_refl _)
  unfold Fits at this ⊢
  unfold F.liftN
  omega

theorem fitsRename (a : A.Fits n m) (σ : Nat → Nat) (ok : ∀ i, i < n → σ i < k) :
    (A.rename σ).Fits k m := by
  induction A generalizing n k m σ <;>
    simp only [Fits,rename,obj,num,Nat.max_le] at a ⊢
  case eq i j | mem i j | prec i j => exact ⟨⟨ok i a.1.1,ok j a.1.2⟩,a.2⟩
  case roof i | bank i | row _ i => exact ⟨ok i a.1,a.2⟩
  case numEq | lt => exact ⟨Nat.zero_le _,a.2⟩
  case neg _ ih => exact ih a σ ok
  case conj _ _ l r =>
    have x := l ⟨a.1.1,a.2.1⟩ σ ok
    have y := r ⟨a.1.2,a.2.2⟩ σ ok
    exact ⟨⟨x.1,y.1⟩,x.2,y.2⟩
  case ex B ih =>
    have up : ∀ i, i < n+1 → ZF.up σ i < k+1 := by
      intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (ok i (Nat.lt_of_succ_lt_succ hi))
    have x := ih (m := m) ⟨by omega,a.2⟩ _ up
    unfold Fits at x
    exact ⟨by omega,x.2⟩
  case exN _ ih =>
    have x := ih (m := m+1) ⟨a.1,by omega⟩ σ ok
    unfold Fits at x
    exact ⟨x.1,by omega⟩

theorem widthSub (t : Num) (a : width t ≤ m) (σ : Nat → Num)
    (ok : ∀ i, i < m → width (σ i) ≤ k) : width (subTerm σ t) ≤ k := by
  induction t <;> simp only [width,subTerm,Nat.max_le] at a ⊢
  case var i => exact ok i a
  case zero => exact Nat.zero_le _
  case succ _ ih => exact ih a
  case add _ _ l r | mul _ _ l r => exact ⟨l a.1,r a.2⟩

theorem fitsSub (a : A.Fits n m) (σ : Nat → Num) (ok : ∀ i, i < m → width (σ i) ≤ k) :
    (A.substN σ).Fits n k := by
  induction A generalizing n k m σ <;>
    simp only [Fits,substN,obj,num,Nat.max_le] at a ⊢
  case eq | mem | prec | roof | bank => exact ⟨a.1,Nat.zero_le _⟩
  case row t _ => exact ⟨a.1,widthSub t a.2 σ ok⟩
  case numEq t u | lt t u => exact ⟨a.1,widthSub t a.2.1 σ ok,widthSub u a.2.2 σ ok⟩
  case neg _ ih => exact ih a σ ok
  case conj _ _ l r =>
    have x := l ⟨a.1.1,a.2.1⟩ σ ok
    have y := r ⟨a.1.2,a.2.2⟩ σ ok
    exact ⟨⟨x.1,y.1⟩,x.2,y.2⟩
  case ex _ ih =>
    have x := ih (n := n+1) ⟨by omega,a.2⟩ σ ok
    unfold Fits at x
    exact ⟨by omega,x.2⟩
  case exN _ ih =>
    have up : ∀ i, i < m+1 → width (under σ i) ≤ k+1 := by
      intro i hi
      cases i with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i => exact widthNext _ (ok i (Nat.lt_of_succ_lt_succ hi))
    have x := ih (n := n) ⟨a.1,by omega⟩ _ up
    unfold Fits at x
    exact ⟨x.1,by omega⟩

theorem fitsObjOpen {i : Nat} (a : A.ex.Fits n m) (hi : i < n) :
    (A.inst i).Fits n m := by
  simp only [Fits,obj,num] at a
  apply fitsRename (n := n+1) (m := m) (A := A) ⟨by omega,a.2⟩
  intro j hj
  cases j with
  | zero => exact hi
  | succ j => exact Nat.lt_of_succ_lt_succ hj

theorem fitsNumOpen {t : Num} (a : A.exN.Fits n m) (ht : width t ≤ m) :
    (A.instN t).Fits n m := by
  simp only [Fits,obj,num] at a
  apply fitsSub (m := m+1) (n := n) (A := A) ⟨a.1,by omega⟩
  intro j hj
  cases j with
  | zero => exact ht
  | succ j => exact Nat.lt_of_succ_lt_succ hj

end TimeTravelZF.Aux.Replay
