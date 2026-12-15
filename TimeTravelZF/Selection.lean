import TimeTravelZF.AuxTransport

/-! The fresh element occupies slot zero. The old parameters start at
offset r and move together every time a representative is opened. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Selection
open F Der ZF.Bisimulation

def slots (i r : Nat) := ZF.push i (fun t => t+r)
def matrix (A : ZF.Formula) (i r : Nat) := (templates.translate A).rename (slots i r)
def atArg (A : ZF.Formula) (i r : Nat) := embed (matrix A i r)
def law (A : ZF.Formula) (b a r : Nat) :=
  all ((mem 0 (b+1)).iff (conj (mem 0 (a+1)) (atArg A 0 (r+1))))

variable {n k i j a b r : Nat} {A : ZF.Formula} {Γ : Ctx}

theorem fitsSlots (hi : i < n) (hr : k+r ≤ n) :
    ∀ t, t < k+1 → slots i r t < n := by
  intro t ht
  cases t with
  | zero => exact hi
  | succ t => change t+r < n; omega

theorem move (σ : Nat → Nat) (h : ∀ t, σ (t+r) = t+j) :
    (atArg A i r).rename σ = atArg A (σ i) j := by
  have e : σ ∘ slots i r = slots (σ i) j := by
    funext t
    cases t with
    | zero => rfl
    | succ t => exact h t
  unfold atArg matrix
  rw [embed_rename, ZF.Formula.rename_comp, e]

theorem liftArg (A : ZF.Formula) (i r : Nat) :
    (atArg A i r).lift = atArg A (i+1) (r+1) :=
  move Nat.succ (fun _ => rfl)

theorem liftLaw (A : ZF.Formula) (b a r : Nat) :
    (law A b a r).lift = law A (b+1) (a+1) (r+1) := by
  have e : (atArg A 0 (r+1)).rename (ZF.up Nat.succ) = atArg A 0 (r+2) :=
    move (i := 0) (ZF.up Nat.succ) (fun _ => rfl)
  simp only [law, lift, all, F.iff, imp, rename, e]
  rfl

theorem rawLaw (A : ZF.Formula) : exactMembers (test 0 (matrix A 0 2)) = law A 0 1 2 := by
  have e : (atArg A 0 2).rename (ZF.up Nat.succ) = atArg A 0 3 :=
    move (i := 0) (ZF.up Nat.succ) (fun _ => rfl)
  change all ((mem 0 1).iff ((conj (mem 0 1) (atArg A 0 2)).rename (ZF.up Nat.succ))) = _
  rw [rename, e]
  rfl

def read (hi : i < n) (h : law A b a r ∈ Γ)
    (next : Der n 0 ((mem i b).iff (conj (mem i a) (atArg A i r)) :: Γ)) : Der n 0 Γ := by
  have e : (atArg A 0 (r+1)).rename (ZF.push i id) = atArg A i r :=
    move (i := 0) (ZF.push i id) (fun _ => rfl)
  unfold law at h
  apply useAll hi h
  simp only [inst, F.iff, imp, rename, e, ZF.push_zero, ZF.push_succ, id_eq]
  exact next

def transfer (sc : A.Scoped (k+1)) (hi : i < n) (hj : j < n) (hr : k+r ≤ n)
    (eq : sameAt 1 0 ∈ Γ) (order : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (yes : atArg A i r ∈ Γ) (no : (atArg A j r).neg ∈ Γ) : Der n 0 Γ := by
  refine transportMatrix sc (fitsSlots hi hr) (fitsSlots hj hr) ?_ eq yes no
  intro t _
  cases t with
  | zero => exact Or.inr order
  | succ => exact Or.inl rfl

end TimeTravelZF.Aux.Selection
