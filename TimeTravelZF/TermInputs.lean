import TimeTravelZF.TraceExtraction

/-! The offset counts object witnesses introduced since the arithmetic
inputs were bound. A numerical substitution records which term each
input represents. Fresh witnesses change the offset alone. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Der Rows Trace
open TimeTravelZF.Aux.Union (tail)

structure Inputs (n m k d : Nat) (σ : Nat → Num) (Γ : Ctx) : Prop where
  bound : k+d ≤ n
  fits : ∀ i, i < k → width (σ i) ≤ m
  arg : ∀ i, i < k → represents (σ i) (i+d) ∈ Γ

variable {n m k d z : Nat} {Γ : Ctx} {σ : Nat → Num} {a b : Num}

theorem termFits {m k : Nat} (σ : Nat → Num) (ok : ∀ i, i < k → width (σ i) ≤ m)
  (a : Num) (ha : a.arity ≤ k) : width (subTerm σ a) ≤ m := by
  induction a with
  | var i => exact ok i ha
  | zero => exact Nat.zero_le _
  | succ _ ih => exact ih ha
  | add _ _ l r | mul _ _ l r =>
    simp only [Signed.Term.arity, Nat.max_le] at ha
    exact Nat.max_le.mpr ⟨l ha.1,r ha.2⟩

namespace Inputs

variable (h : Inputs n m k d σ Γ)
include h

theorem cons (A : F) : Inputs n m k d σ (A :: Γ) :=
  ⟨h.bound,h.fits,fun i hi => List.mem_cons_of_mem _ (h.arg i hi)⟩

theorem shift : Inputs (n+1) m k (d+1) σ (Γ.map lift) := by
  refine ⟨by have := h.bound; omega,h.fits,?_⟩
  intro i hi
  rw [← Nat.add_assoc, ← liftRep]
  exact upMem (h.arg i hi)

theorem termWidth (t : Num) (ht : t.arity ≤ k) : width (subTerm σ t) ≤ m :=
  termFits σ h.fits t ht

end Inputs

def value (d z : Nat) (t : Num) :=
  embed (ZF.Bisimulation.templates.translate (ZF.Omega.value d z t))

structure TermProof (t : Num) where
  read : ∀ {n m k d z : Nat} {Γ : Ctx} {σ : Nat → Num},
    Inputs n m k d σ Γ → t.arity ≤ k → z < n → value d z t ∈ Γ →
    (represents (subTerm σ t) z).neg ∈ Γ → Der n m Γ
  give : ∀ {n m k d z : Nat} {Γ : Ctx} {σ : Nat → Num},
    Inputs n m k d σ Γ → t.arity ≤ k → z < n → represents (subTerm σ t) z ∈ Γ →
    (value d z t).neg ∈ Γ → Der n m Γ

def variableProof (i : Nat) : TermProof (.var i) where
  read := by
    intro n m k d z Γ σ h hi hz a bad
    have b := h.bound
    change i < k at hi
    exact readVariable hz (y := i+d) (by omega) (h.arg i hi) a bad
  give := by
    intro n m k d z Γ σ h hi hz a bad
    have b := h.bound
    change i < k at hi
    exact giveVariable (h.fits i hi) hz (y := i+d) (by omega) (h.arg i hi) a bad

def zeroProof : TermProof .zero where
  read := fun _ _ hz a bad => toZero hz a bad
  give := fun _ _ hz a bad => fromZero hz a bad

def successorProof (p : TermProof a) : TermProof (.succ a) where
  read := by
    intro n m k d z Γ σ h ha hz pos bad
    apply readNext (A := value (d+1) 0 a) (h.termWidth a ha) hz pos bad
    exact p.read (((h.shift.cons _).cons _).cons _) ha (z := 0) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  give := by
    intro n m k d z Γ σ h ha hz pos bad
    apply giveNext (A := value (d+1) 0 a) (h.termWidth a ha) hz pos bad
    exact p.give ((h.shift.cons _).cons _) ha (z := 0) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def twoValues (d : Nat) (a b : Num) (C : F) :=
  ex (ex (conj (value (d+2) 1 a) (conj (value (d+2) 0 b) C)))

def readTwo {C : F} (l : TermProof a) (r : TermProof b)
    (h : Inputs n m k d σ Γ) (ha : a.arity ≤ k) (hb : b.arity ≤ k)
    (pos : twoValues d a b C ∈ Γ)
    (next : Der (n+2) m (represents (subTerm σ a) 1 :: represents (subTerm σ b) 0 ::
      C :: (Γ.map lift).map lift)) : Der n m Γ := by
  unfold twoValues at pos
  apply openThree pos
  apply cut (fitRep (h.termWidth b hb) (x := 0) (by omega))
  · apply cut (fitRep (h.termWidth a ha) (x := 1) (by omega))
    · refine keep ?_ next
      intro X hX
      simp only [List.mem_cons] at hX ⊢
      rcases hX with rfl | rfl | rfl | old <;> simp_all only [eq_self, or_true, true_or]
    exact l.read (((((h.shift.shift.cons _).cons _).cons _).cons _).cons _) ha (z := 1)
      (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact r.read ((((h.shift.shift.cons _).cons _).cons _).cons _) hb (z := 0) (by omega)
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def chooseFor {A : F} (ha : width a ≤ m) (bad : A.ex.neg ∈ Γ)
    (next : Der (n+1) m (A.neg :: represents a 0 :: Γ.map lift)) : Der n m Γ := by
  apply chooseRep ha
  apply instanceAt (A := A.rename (ZF.up Nat.succ)) (Nat.succ_pos _)
    (List.mem_cons_of_mem _ (upMem bad))
  rw [cancel]
  exact next

def giveTwo {C : F} (l : TermProof a) (r : TermProof b)
    (h : Inputs n m k d σ Γ) (ha : a.arity ≤ k) (hb : b.arity ≤ k)
    (bad : (twoValues d a b C).neg ∈ Γ)
    (next : Der (n+2) m (represents (subTerm σ a) 1 :: represents (subTerm σ b) 0 ::
      C.neg :: (Γ.map lift).map lift)) : Der n m Γ := by
  unfold twoValues at bad
  apply chooseFor (h.termWidth a ha) bad
  apply chooseFor (h.termWidth b hb) (List.mem_cons_self ..)
  simp only [List.map_cons, liftRep]
  apply split (List.mem_cons_self ..)
  · exact l.give (((((h.shift.shift.cons _).cons _).cons _).cons _).cons _) ha (z := 1)
      (by omega) (by simp) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact r.give ((((((h.shift.shift.cons _).cons _).cons _).cons _).cons _).cons _) hb
      (z := 0) (by omega) (by simp) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hX
  simp only [List.mem_cons] at hX ⊢
  rcases hX with rfl | rfl | rfl | old <;> simp_all only [eq_self, or_true, true_or]

end TimeTravelZF.Aux.ArithTransfer
