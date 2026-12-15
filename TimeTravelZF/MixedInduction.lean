import TimeTravelZF.NoSelf

/-! Derive induction by splitting a least counterexample into zero or a
successor. In the successor branch slot zero is its predecessor, slot
one the minimum, and all original parameters move past both. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F Der
open TimeTravelZF.Aux.Union (tail)

theorem subTerm_comp (τ σ : Nat → Num) (t : Num) :
    subTerm τ (subTerm σ t) = subTerm (subTerm τ ∘ σ) t := by
  induction t <;> simp_all [subTerm]

theorem under_shift (σ : Nat → Num) (t : Num) :
    subTerm (under σ) (subTerm nextVar t) = subTerm nextVar (subTerm σ t) := by
  rw [subTerm_comp, subTerm_comp]
  rfl

theorem subN_comp (τ σ : Nat → Num) (A : F) :
    (A.substN σ).substN τ = A.substN (subTerm τ ∘ σ) := by
  induction A generalizing τ σ <;> simp_all only [substN, subTerm_comp]
  have e : subTerm (under τ) ∘ under σ = under (subTerm τ ∘ σ) := by
    funext k
    cases k with
    | zero => rfl
    | succ i => exact under_shift τ (σ i)
  rw [e]

theorem subN_id (A : F) : A.substN Signed.Term.var = A := by
  have t (a : Num) : subTerm Signed.Term.var a = a := by
    induction a <;> simp_all [subTerm]
  have e : under Signed.Term.var = Signed.Term.var := by funext k; cases k <;> rfl
  induction A <;> simp_all only [substN]

theorem cancelN (A : F) : (A.substN (under nextVar)).instN (.var 0) = A := by
  have e : subTerm (ZF.push (.var 0) Signed.Term.var) ∘ under nextVar =
      Signed.Term.var := by funext k; cases k <;> rfl
  rw [instN, subN_comp, e, subN_id]

theorem fitsSubN {n m l : Nat} {σ : Nat → Num} {A : F}
    (h : A.Fits n m) (ok : ∀ k, k < m → width (σ k) ≤ l) :
    (A.substN σ).Fits n l := by
  have term {m l : Nat} {σ : Nat → Num} (hσ : ∀ k, k < m → width (σ k) ≤ l)
      (t : Num) (ht : width t ≤ m) : width (subTerm σ t) ≤ l := by
    induction t <;> simp_all only [width, subTerm, Nat.max_le] <;> first | omega | exact hσ _ ht | constructor <;> trivial
  induction A generalizing n m l σ with
  | exN A ih =>
    have old : A.Fits n (m+1) := by simp only [Fits, obj, num] at h ⊢; omega
    have step : ∀ k, k < m+1 → width (under σ k) ≤ l+1 := by
      intro k hk
      cases k with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i => exact widthNext _ (ok i (by omega))
    have yes := ih old step
    simp only [Fits, substN, obj, num] at yes ⊢
    omega
  | ex A ih =>
    have old : A.Fits (n+1) m := by simp only [Fits, obj, num] at h ⊢; omega
    have yes := ih old ok
    simp only [Fits, substN, obj, num] at yes ⊢
    omega
  | conj A B ih jh =>
    simp only [Fits, obj, num, Nat.max_le] at h
    have ha := ih (n := n) ⟨h.1.1, h.2.1⟩ ok
    have hb := jh (n := n) ⟨h.1.2, h.2.2⟩ ok
    simp only [Fits, substN, obj, num] at ha hb ⊢
    omega
  | neg A ih => exact ih h ok
  | row t x => exact ⟨h.1, term ok t h.2⟩
  | numEq i j | lt i j =>
    have hh : max (width i) (width j) ≤ m := h.2
    exact ⟨h.1, Nat.max_le.mpr ⟨term ok i (by omega), term ok j (by omega)⟩⟩
  | _ => exact ⟨h.1, Nat.zero_le _⟩

namespace Der
variable {n m : Nat} {Γ : Ctx} {t : Num}

def byPred (ht : width t ≤ m)
    (base : Der n m (numEq t .zero :: Γ))
    (step : Der n (m+1) (numEq (subTerm nextVar t) (.succ (.var 0)) :: Γ.map liftN)) :
    Der n m Γ := by
  have w := widthNext _ ht
  have fit : (predecessor t).Fits n m := by
    simp only [predecessor, Fits, obj, num, width]
    omega
  refine cut fit ?_ (pred ht (List.mem_cons_self ..))
  unfold predecessor
  apply casesOr (List.mem_cons_self ..)
  · refine keep ?_ base
    intro X hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun q => List.mem_cons_of_mem _ q))
  apply witnessN (List.mem_cons_self ..)
  refine keep ?_ step
  intro X hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun q => tail q))

def byMinimum {P : F} (fit : P.Fits n (m+1)) (ht : width t ≤ m) (h : P.instN t ∈ Γ)
    (base : ∀ {Δ : Ctx}, numEq (.var 0) .zero ∈ Δ → P ∈ Δ → Der n (m+1) Δ)
    (step : ∀ {Δ : Ctx}, numEq (.var 1) (.succ (.var 0)) ∈ Δ → P.liftN ∈ Δ →
      (P.substN (under nextVar)).neg ∈ Δ → Der n (m+2) Δ) : Der n m Γ := by
  have ok : (P.substN (under nextVar)).Fits n (m+2) := by
    apply fitsSubN fit
    intro k hk
    cases k <;> simp [under, nextVar, width, subTerm] <;> omega
  have wf : (leastNumber P).Fits n m := by
    simp only [leastNumber, Fits, obj, num, width] at fit ok ⊢
    omega
  refine cut wf ?_ (least fit ht (List.mem_cons_of_mem _ h) (List.mem_cons_self ..))
  unfold leastNumber
  apply openBothN (List.mem_cons_self ..)
  apply byPred (t := .var 0) (by simp [width])
  · exact base (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.map_cons]
  apply instanceN (t := .var 0) (by simp [width]) (A :=
    conj (lt (.var 0) (.var 2)) ((P.substN (under nextVar)).substN (under nextVar)))
    (tail (List.mem_cons_self ..))
  change Der _ _ ((conj (lt (.var 0) (.var 1))
    (((P.substN (under nextVar)).substN (under nextVar)).instN (.var 0))).neg :: _)
  rw [cancelN]
  apply split (List.mem_cons_self ..)
  · refine putGap (i := .var 0) (j := .var 1) (z := .zero) (by simp [width])
      (by simp [width]) (Nat.zero_le _) ?_ (List.mem_cons_self ..)
    exact ((Calculation.addSucc _ _).trans (.succ (.addZero _))).trans
      (.symm (.hyp (tail (List.mem_cons_self ..))))
  · exact step (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)

end Der
end TimeTravelZF.Aux
