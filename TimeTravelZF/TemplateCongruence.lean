import TimeTravelZF.ObjectTranslation
import TimeTravelZF.SetProof

/-! Reduce substitutivity for an arbitrary matrix to the two atomic
congruence derivations. This is a proof transformation parameterized by
the relevant target rules. It asserts no additional axiom of T. -/

set_option autoImplicit false

namespace TimeTravelZF.ZF.ObjectTranslation

variable (T : ObjectTranslation)

/-- Negation reverses the two assignments. Keep both orientations available
without requiring a symmetry cut at every negation. -/
def Related (Γ : Context) (i j : Nat) : Prop :=
  i = j ∨ atom T.equality i j ∈ Γ ∨ atom T.equality j i ∈ Γ

theorem Related.symm {T : ObjectTranslation} {Γ : Context} {i j : Nat}
    (h : T.Related Γ i j) : T.Related Γ j i := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem Related.weaken {T : ObjectTranslation} {Γ Δ : Context} {i j : Nat}
    (h : T.Related Γ i j) (sub : ∀ A ∈ Γ, A ∈ Δ) : T.Related Δ i j := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (sub _ h))
  · exact Or.inr (Or.inr (sub _ h))

theorem Related.lift {T : ObjectTranslation} {Γ : Context} {i j : Nat}
    (h : T.Related Γ i j) : T.Related (Γ.map Formula.lift) (i+1) (j+1) := by
  have shift (x y : Nat) (m : atom T.equality x y ∈ Γ) :
      atom T.equality (x+1) (y+1) ∈ Γ.map Formula.lift :=
    List.mem_map.mpr ⟨_, m, rename_atom T.eqScope Nat.succ x y⟩
  rcases h with h | h | h
  · exact Or.inl (congrArg Nat.succ h)
  · exact Or.inr (Or.inl (shift _ _ h))
  · exact Or.inr (Or.inr (shift _ _ h))

/-- These are exactly the target constructors used in the recursion.
The atomic cases must be supplied for the chosen two templates. -/
structure Rules (R : Nat → Context → Type) where
  atomic : ∀ {n Γ D i j k l}, (D = T.equality ∨ D = T.membership) →
    i < n → j < n → k < n → l < n → T.Related Γ i k → T.Related Γ j l →
    atom D i j ∈ Γ → (atom D k l).neg ∈ Γ → R n Γ
  doubleNeg : ∀ {n Γ A}, Formula.neg (.neg A) ∈ Γ → R n (A :: Γ) → R n Γ
  unpack : ∀ {n Γ A B}, Formula.conj A B ∈ Γ → R n (A :: B :: Γ) → R n Γ
  split : ∀ {n Γ A B}, Formula.neg (.conj A B) ∈ Γ →
    R n (A.neg :: Γ) → R n (B.neg :: Γ) → R n Γ
  witness : ∀ {n Γ A}, Formula.ex A ∈ Γ → R (n+1) (A :: Γ.map Formula.lift) → R n Γ
  instanceAt : ∀ {n Γ A i}, i < n → Formula.neg (.ex A) ∈ Γ →
    R n ((A.instantiate i).neg :: Γ) → R n Γ

private theorem reopen (B : Formula) : ((B.rename (up Nat.succ)).instantiate 0) = B := by
  have cancel : push 0 id ∘ up Nat.succ = id := by funext i; cases i <;> rfl
  rw [Formula.instantiate, Formula.rename_comp, cancel, Formula.rename_id]

variable {T} {R : Nat → Context → Type}

/-- The endpoints may be arbitrary renamings of all free slots. -/
def congruence (L : T.Rules R) (A : Formula) {m n : Nat} {Γ : Context}
    {σ τ : Nat → Nat} (sc : A.Scoped m) (hs : ∀ i, i < m → σ i < n)
    (ht : ∀ i, i < m → τ i < n) (eq : ∀ i, i < m → T.Related Γ (σ i) (τ i))
    (pos : (T.translate A).rename σ ∈ Γ) (neg : ((T.translate A).rename τ).neg ∈ Γ) :
    R n Γ := by
  cases A with
  | eq i j =>
    rw [Formula.scoped_eq] at sc
    rw [translate, rename_atom T.eqScope] at pos neg
    exact L.atomic (Or.inl rfl) (hs i sc.1) (hs j sc.2) (ht i sc.1) (ht j sc.2)
      (eq i sc.1) (eq j sc.2) pos neg
  | mem i j =>
    rw [Formula.scoped_mem] at sc
    rw [translate, rename_atom T.memScope] at pos neg
    exact L.atomic (Or.inr rfl) (hs i sc.1) (hs j sc.2) (ht i sc.1) (ht j sc.2)
      (eq i sc.1) (eq j sc.2) pos neg
  | neg a =>
    simp only [translate, Formula.rename] at pos neg
    apply L.doubleNeg neg
    exact congruence L a sc ht hs (fun i hi => (eq i hi).symm.weaken (fun _ h => List.mem_cons_of_mem _ h))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  | conj a b =>
    rw [Formula.scoped_conj] at sc
    simp only [translate, Formula.rename] at pos neg
    apply L.unpack pos
    apply L.split (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ neg))
    · exact congruence L a sc.1 hs ht (fun i hi => (eq i hi).weaken (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
        (by simp) (by simp)
    · exact congruence L b sc.2 hs ht (fun i hi => (eq i hi).weaken (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
        (by simp) (by simp)
  | ex a =>
    rw [Formula.scoped_ex] at sc
    simp only [translate, Formula.rename] at pos neg
    apply L.witness pos
    have old := List.mem_map_of_mem (f := Formula.lift) neg
    simp only [Formula.lift, Formula.rename] at old
    apply L.instanceAt (Nat.succ_pos n) (List.mem_cons_of_mem _ old)
    rw [reopen]
    have bounds {f : Nat → Nat} (h : ∀ i, i < m → f i < n) :
        ∀ i, i < m+1 → up f i < n+1 := by
      intro i hi
      cases i with
      | zero => exact Nat.succ_pos _
      | succ i => exact Nat.succ_lt_succ (h i (Nat.lt_of_succ_lt_succ hi))
    refine congruence L a sc (bounds hs) (bounds ht) ?_ (by simp) (by simp)
    intro i hi
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      exact (eq i (Nat.lt_of_succ_lt_succ hi)).lift.weaken
        (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

termination_by structural A

/-- Discharge the equality replacement leaf of a source script. -/
def replacement (L : T.Rules R) (B : Formula) {n i j : Nat} {Γ : Context}
    (sc : B.Scoped (n+1)) (hi : i < n) (hj : j < n)
    (eq : atom T.equality i j ∈ Γ)
    (pos : T.translate (B.instantiate i) ∈ Γ)
    (neg : (T.translate (B.instantiate j)).neg ∈ Γ) : R n Γ := by
  rw [instantiate] at pos neg
  have bounds (k : Nat) (hk : k < n) : ∀ r, r < n+1 → push k id r < n := by
    intro r hr
    cases r with
    | zero => exact hk
    | succ r => exact Nat.lt_of_succ_lt_succ hr
  refine congruence L B sc (bounds i hi) (bounds j hj) ?_ pos neg
  intro r _
  cases r with
  | zero => exact Or.inr (Or.inl eq)
  | succ r => exact Or.inl rfl

end TimeTravelZF.ZF.ObjectTranslation
