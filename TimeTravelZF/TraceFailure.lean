import TimeTravelZF.TraceLabels

/-! Fix the first argument. A failure at i consists of an arbitrary
representative of i and an arbitrary representative of the required
output with no trace between the specified endpoints. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace.Op
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m x y z : Nat} {Γ : Ctx} {p i j : Num} {o : Op}

def failure (o : Op) (p i : Num) (x : Nat) :=
  conj (represents p x) (ex (ex (conj (represents i 1)
    (conj (represents (o.result p i) 0) (o.rel.test (x+2) 1 0).neg))))

theorem fitFailure (o : Op) (hp : width p ≤ m) (hi : width i ≤ m) (hx : x < n) :
    (o.failure p i x).Fits n m := by
  have a : (represents p x).Fits n m := fitRep hp hx
  have b : (represents i 1).Fits (n+2) m := fitRep hi (by omega)
  have c : (represents (o.result p i) 0).Fits (n+2) m := fitRep (o.fitsResult hp hi) (by omega)
  have d : (o.rel.test (x+2) 1 0).Fits (n+2) m := o.rel.fits (by omega) (by omega) (by omega)
  simp only [failure, Fits, obj, num] at a b c d ⊢
  omega

theorem subFailure (o : Op) (σ : Nat → Num) (p i : Num) (x : Nat) :
    (o.failure p i x).substN σ = o.failure (subTerm σ p) (subTerm σ i) x := by
  simp only [failure, substN, substRep, subResult, Relation.test, substEmbed]

theorem renFailure (o : Op) (σ : Nat → Nat) (p i : Num) (x : Nat) :
    (o.failure p i x).rename σ = o.failure p i (σ x) := by
  simp only [failure, rename, renameRep, Relation.renameTest]
  rfl

def previous (hy : y < n) (hz : z < n) (ih : (o.failure p i x).neg ∈ Γ)
    (a : represents p x ∈ Γ) (b : represents i y ∈ Γ) (c : represents (o.result p i) z ∈ Γ)
    (bad : (o.rel.test x y z).neg ∈ Γ) : Der n m Γ := by
  unfold failure at ih
  apply split ih
  · exact clash (List.mem_cons_of_mem _ a) (List.mem_cons_self ..)
  apply instanceAt hy (List.mem_cons_self ..)
  simp only [inst, rename, renameRep, Relation.renameTest, ZF.push_zero, ZF.push_succ,
    ZF.up_zero, ZF.up_succ, id_eq]
  apply instanceAt hz (List.mem_cons_self ..)
  simp only [inst, rename, renameRep, Relation.renameTest, ZF.push_zero, ZF.push_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := represents i y) (by simp [b]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := represents (o.result p i) z) (by simp [c]) (List.mem_cons_self ..)
  exact clash (A := (o.rel.test x y z).neg) (by simp [bad]) (List.mem_cons_self ..)

def openFailure (h : o.failure p i x ∈ Γ)
    (next : Der (n+2) m (represents p (x+2) :: represents i 1 :: represents (o.result p i) 0 ::
      (o.rel.test (x+2) 1 0).neg :: (Γ.map lift).map lift)) : Der n m Γ := by
  unfold failure at h
  apply unpack h
  apply openThree (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [List.map_cons, liftRep]
  refine keep ?_ next
  intro X hX
  simp only [List.mem_cons] at hX ⊢
  rcases hX with rfl | rfl | rfl | rfl | old <;> simp_all only [or_true, true_or, eq_self]

def baseCase (hp : width p ≤ m) (hi : width i ≤ m) (hx : x < n)
    (e : numEq i .zero ∈ Γ) (h : o.failure p i x ∈ Γ) : Der n m Γ := by
  apply openFailure h
  apply usingLabel hi (j := .zero) (x := 1) (Nat.zero_le _) (by omega)
    (.hyp (tail (tail (upMem (upMem e))))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply usingLabel (o.fitsResult hp hi) (o.fitsOrigin hp) (x := 0) (by omega)
    (o.atZero p (List.mem_cons_of_mem _ (tail (tail (upMem (upMem e))))))
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
  apply cut (fitsVacant (x := 1) (by omega))
  · apply cut (o.fitsStart (x := x+2) (z := 0) (by omega) (by omega))
    · exact initial (o := o) (x := x+2) (y := 1) (z := 0) (by omega) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..) (by simp)
    · exact supplyStart (o := o) hp (x := x+2) (z := 0) (by omega) (by omega)
        (by simp) (by simp) (List.mem_cons_self ..)
  exact fromZero (x := 1) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Trace.Op
