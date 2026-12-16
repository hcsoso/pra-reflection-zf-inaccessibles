import TimeTravelZF.TermTransfer

/-! An arithmetic atom asks for two values, then compares the objects.
On representatives these two comparisons are numerical equality and
strict order. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

def object (k : Nat) (A : Signed.Formula) :=
  embed (ZF.Bisimulation.templates.translate (ZF.Omega.translate k A))

def numericAtom (σ : Nat → Num) : Signed.Atom → F
  | .eq a b => numEq (subTerm σ a) (subTerm σ b)
  | .lt a b => lt (subTerm σ a) (subTerm σ b)

def numeric (σ : Nat → Num) : Signed.Formula → F
  | .atom t => numericAtom σ t
  | .neg A => (numeric σ A).neg
  | .conj A B => conj (numeric σ A) (numeric σ B)
  | .ex A => exN (numeric (under σ) A)

theorem fixNumeric (σ : Nat → Num) (A : Signed.Formula) (ρ : Nat → Nat) :
    (numeric σ A).rename ρ = numeric σ A := by
  induction A generalizing σ with
  | atom t => cases t <;> rfl
  | _ => simp_all only [numeric, rename]

theorem fixObject (σ : Nat → Num) (k : Nat) (A : Signed.Formula) :
    (object k A).substN σ = object k A := substEmbed ..

structure FormulaProof (A : Signed.Formula) where
  read : ∀ {n m k : Nat} {Γ : Ctx} {σ : Nat → Num},
    Inputs n m k 0 σ Γ → A.arity ≤ k → k < n → leastInductive k ∈ Γ →
    object k A ∈ Γ → (numeric σ A).neg ∈ Γ → Der n m Γ
  give : ∀ {n m k : Nat} {Γ : Ctx} {σ : Nat → Num},
    Inputs n m k 0 σ Γ → A.arity ≤ k → k < n → leastInductive k ∈ Γ →
    numeric σ A ∈ Γ → (object k A).neg ∈ Γ → Der n m Γ

variable {n m x y : Nat} {Γ : Ctx} {i j : Num}

def compare (t : Test) (hi : width i ≤ m) (hj : width j ≤ m) (hx : x < n) (hy : y < n)
    (l : represents i x ∈ Γ) (r : represents j y ∈ Γ)
    (next : Der n m ((t.objTest x y).iff (t.numTest i j) :: Γ)) : Der n m Γ := by
  have fit : ((t.objTest x y).iff (t.numTest i j)).Fits n m := by
    have a : (t.objTest x y).Fits n m := t.fitTest hx hy
    have b : (t.numTest i j).Fits n m := by
      cases t <;> exact ⟨Nat.zero_le _,Nat.max_le.mpr ⟨hi,hj⟩⟩
    simp only [F.iff, imp, Fits, obj, num] at a b ⊢
    omega
  exact cut fit next (t.onRepresentatives hi hj hx hy (List.mem_cons_of_mem _ l)
    (List.mem_cons_of_mem _ r) (List.mem_cons_self ..))

def atom (t : Test) (a b : Num) : Signed.Formula :=
  .atom (match t with | .equality => .eq a b | .membership => .lt a b)

theorem atomArity (t : Test) (a b : Num) : (atom t a b).arity = max a.arity b.arity := by
  cases t <;> rfl

theorem objectAtom (t : Test) (k : Nat) (a b : Num) :
    object k (atom t a b) = twoValues 0 a b (t.objTest 1 0) := by cases t <;> rfl

theorem numAtom (t : Test) (σ : Nat → Num) (a b : Num) :
    numeric σ (atom t a b) = t.numTest (subTerm σ a) (subTerm σ b) := by cases t <;> rfl

def atomProof (t : Test) (a b : Num) : FormulaProof (atom t a b) where
  read := by
    intro n m k Γ σ h ht _ _ pos bad
    rw [atomArity, Nat.max_le] at ht
    rw [objectAtom] at pos
    apply readTwo (terms a) (terms b) h ht.1 ht.2 pos
    have deny := upMem (upMem bad)
    simp only [lift, rename, fixNumeric] at deny
    rw [numAtom] at deny
    apply compare t (h.termWidth a ht.1) (h.termWidth b ht.2) (x := 1) (y := 0)
      (by omega) (by omega) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
    exact clash (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail deny)))
  give := by
    intro n m k Γ σ h ht _ _ pos bad
    rw [atomArity, Nat.max_le] at ht
    rw [objectAtom] at bad
    apply giveTwo (terms a) (terms b) h ht.1 ht.2 bad
    have arg := upMem (upMem pos)
    simp only [lift, fixNumeric] at arg
    rw [numAtom] at arg
    apply compare t (h.termWidth a ht.1) (h.termWidth b ht.2) (x := 1) (y := 0)
      (by omega) (by omega) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    apply useReverse (List.mem_cons_self ..) (tail (tail arg))
    exact clash (List.mem_cons_self ..) (tail (tail (List.mem_cons_self ..)))

end TimeTravelZF.Aux.ArithTransfer
