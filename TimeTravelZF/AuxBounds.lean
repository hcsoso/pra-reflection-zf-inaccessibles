import TimeTravelZF.AuxRules

/-! Derived rules for raw objects. The continuation receives fresh
variables in front of the old object context. The number context stays fixed. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

def law (C : ZF.Formula) : F :=
  all (iff (mem 0 1) (conj (prec 0 1) ((embed C).rename (ZF.up Nat.succ))))

def exactMembers (C : ZF.Formula) : F :=
  all (iff (mem 0 1) ((embed C).rename (ZF.up Nat.succ)))

namespace Der
variable {n m i b : Nat} {Γ : Ctx}

def withRoof (hi : i < n)
    (d : Der (n+1) m (roof 0 :: prec (i+1) 0 :: Γ.map lift)) : Der n m Γ := by
  have fit : (common i i).Fits n m := by
    simp only [common, Fits, obj, num]; omega
  refine cut fit ?_ (commonRoof (List.mem_cons_self ..))
  apply witness (A := conj (roof 0) (conj (prec (i+1) 0) (prec (i+1) 0))) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply unpack (A := prec (i+1) 0) (B := prec (i+1) 0) (by simp)
  refine keep ?_ d
  intro X h
  simp only [List.mem_cons, List.map_cons] at h ⊢
  rcases h with rfl | rfl | h <;> simp_all

private theorem fitDefinition {C : ZF.Formula} (hi : i < n) (hb : b < n)
    (hc : C.Scoped (n+1)) : (defineAt i b C).Fits n m := by
  have sc : (C.rename (ZF.up Nat.succ)).Scoped (n+2) := by
    apply ZF.Formula.scoped_rename hc
    intro k hk
    cases k with
    | zero => exact Nat.succ_pos _
    | succ k => exact Nat.succ_lt_succ hk
  have h := embed_fits sc m
  simp only [defineAt, all, F.iff, imp, Fits, num, obj, embed_rename] at h ⊢
  omega

theorem cancel (A : F) :
    (A.rename (ZF.up Nat.succ)).inst 0 = A := by
  have e : ZF.push 0 id ∘ ZF.up Nat.succ = id := by funext k; cases k <;> rfl
  have ident (B : F) : B.rename id = B := by
    induction B <;> simp only [rename, ZF.up_id, id_eq, *]
  rw [inst, rename_comp, e, ident]

/-- The two saved denials provide the defining equivalence even at a
later witness. Both use the same fresh slot zero. -/
def fromFailures {D : F} (h : failures D ∈ Γ)
    (bad : (all (F.iff (mem 0 1) (conj (prec 0 1) D))).neg ∈ Γ) :
    Der n m Γ := by
  unfold failures at h
  apply unpack h
  apply doubleNeg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ bad))
  apply witness (List.mem_cons_self ..)
  simp only [List.map_cons]
  have useLeft {Δ : Ctx} (e : (ex (conj (mem 0 1) D.neg)).neg.lift ∈ Δ) :
      ((conj (mem 0 1) D.neg).rename (ZF.up Nat.succ)).ex.neg ∈ Δ := e
  have useRight {Δ : Ctx} (e : (ex (conj (prec 0 1) (conj D (mem 0 1).neg))).neg.lift ∈ Δ) :
      ((conj (prec 0 1) (conj D (mem 0 1).neg)).rename (ZF.up Nat.succ)).ex.neg ∈ Δ := e
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact edge (i := 0) (j := 1) (by simp) (List.mem_cons_self ..)
    apply instanceAt (A := (conj (mem 0 1) D.neg).rename (ZF.up Nat.succ))
      (Nat.succ_pos _) (useLeft (by simp))
    rw [cancel]
    apply split (List.mem_cons_self ..)
    · exact clash (A := mem 0 1) (by simp) (List.mem_cons_self ..)
    exact clash (A := D.neg) (by simp) (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    apply instanceAt (A := (conj (prec 0 1) (conj D (mem 0 1).neg)).rename (ZF.up Nat.succ))
      (Nat.succ_pos _) (useRight (by simp))
    rw [cancel]
    apply split (List.mem_cons_self ..)
    · exact clash (A := prec 0 1) (by simp) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (A := D) (by simp) (List.mem_cons_self ..)
    exact clash (A := (mem 0 1).neg) (by simp) (List.mem_cons_self ..)

def insert {C : ZF.Formula} (hi : i < n) (hb : b < n)
    (hc : C.Scoped (n+1)) (r : roof b ∈ Γ) (lt : prec i b ∈ Γ)
    (bad : (defineAt i b C).neg ∈ Γ) : Der n m Γ := by
  let D := (embed C).rename (ZF.up Nat.succ)
  have fit : (insertAt i b C).Fits n m := by
    have h : (defineAt i b C).Fits n m := fitDefinition hi hb hc
    simp only [defineAt, insertAt, failures, all, F.iff, imp, Fits, num, obj] at h ⊢
    omega
  refine cut fit ?_ (insertFailures hc (List.mem_cons_of_mem _ r)
    (List.mem_cons_of_mem _ lt) (List.mem_cons_self ..))
  apply witness (A := conj (prec (i+1) 0) (conj (prec 0 (b+1)) (failures D)))
    (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let A := conj (prec (i+1) 0) (conj (prec 0 (b+1)) (law C))
  have deny : ((A.rename (ZF.up Nat.succ)).ex).neg ∈
      (insertAt i b C :: Γ).map lift := List.mem_map_of_mem (f := lift)
        (List.mem_cons_of_mem _ bad)
  apply instanceAt (A := A.rename (ZF.up Nat.succ)) (Nat.succ_pos _)
    (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr deny)))))
  rw [cancel]
  unfold A
  apply split (List.mem_cons_self ..)
  · exact clash (A := prec (i+1) 0) (by simp) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := prec 0 (b+1)) (by simp) (List.mem_cons_self ..)
  exact fromFailures (D := D) (by simp) (List.mem_cons_self ..)

def withInsert {C : ZF.Formula} (hi : i < n) (hb : b < n)
    (hc : C.Scoped (n+1)) (r : roof b ∈ Γ) (lt : prec i b ∈ Γ)
    (d : Der (n+1) m (prec (i+1) 0 :: prec 0 (b+1) :: law C :: Γ.map lift)) :
    Der n m Γ := by
  refine cut (fitDefinition hi hb hc) ?_ (insert hi hb hc (List.mem_cons_of_mem _ r)
    (List.mem_cons_of_mem _ lt) (List.mem_cons_self ..))
  apply witness (A := conj (prec (i+1) 0) (conj (prec 0 (b+1)) (law C))) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply unpack (A := prec 0 (b+1)) (B := law C) (by simp)
  refine keep ?_ d
  intro X h
  simp only [List.mem_cons, List.map_cons] at h ⊢
  rcases h with rfl | rfl | rfl | h <;> simp_all

/-- Use a fresh object witnessing failure of one universal to test another. -/
def compareAll {A B : F} (h : A.all ∈ Γ) (bad : B.all.neg ∈ Γ)
    (d : Der (n+1) m (A :: B.neg :: Γ.map lift)) : Der n m Γ := by
  apply doubleNeg bad
  apply witness (List.mem_cons_self ..)
  have old := List.mem_map_of_mem (f := F.lift) h
  change (ex ((A.rename (ZF.up Nat.succ)).neg)).neg ∈ Γ.map lift at old
  apply instanceAt (Nat.succ_pos n) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))
  change Der _ _ (((A.rename (ZF.up Nat.succ)).inst 0).neg.neg :: _)
  rw [cancel]
  apply doubleNeg (List.mem_cons_self ..)
  refine keep ?_ d
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | hx <;> simp_all

def memberBelow {p : Nat} (hi : i < n)
    (memA : mem 0 i ∈ Γ) (ap : prec i p ∈ Γ) (bad : (prec 0 p).neg ∈ Γ) :
    Der n m Γ := by
  have fit : (prec 0 i).Fits n m := by simp only [Fits, obj, num]; omega
  refine cut fit ?_ (edge (List.mem_cons_of_mem _ memA) (List.mem_cons_self ..))
  exact trans (List.mem_cons_self ..) (List.mem_cons_of_mem _ ap) (List.mem_cons_of_mem _ bad)

end Der
end TimeTravelZF.Aux
