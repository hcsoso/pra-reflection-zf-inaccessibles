import TimeTravelZF.ReadTransition

/-! The minimum rule discharges the ambient context. Include the fixed
input representatives and the two transition clauses in the formula
being minimized. Functionality is only used after this induction. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace.Op
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m f x y : Nat} {Γ : Ctx} {p i j k : Num} {o : Op}

def premises (o : Op) (f x y : Nat) (p j : Num) :=
  conj (represents p x) (conj (represents j y) (conj (o.base f x) (o.steps f x y)))

def shortfall (o : Op) (f x y : Nat) (p j i : Num) :=
  conj (o.premises f x y p j) (conj (within i j) (located f i (o.result p i)).neg)

theorem fitBase (o : Op) (hf : f < n) (hx : x < n) : (o.base f x).Fits n m := by
  have a : (vacant 1).Fits (n+2) m := fitsVacant (by omega)
  have b : (entry (f+2) 1 0).Fits (n+2) m := Relation.entry.fits (by omega) (by omega) (by omega)
  have c : (o.start (x+2) 0).Fits (n+2) m := o.fitsStart (by omega) (by omega)
  simp only [base, Fits, obj, num] at a b c ⊢
  omega

theorem fitAdvance (o : Op) {r w : Nat} (hf : f < n) (hx : x < n) (hr : r < n) (hw : w < n) :
    (o.advance f x r w).Fits n m := by
  have a : (successor 1 (r+2)).Fits (n+2) m := fitsSucc (by omega) (by omega)
  have b : (entry (f+2) 1 0).Fits (n+2) m := Relation.entry.fits (by omega) (by omega) (by omega)
  have c : (o.step (x+2) (w+2) 0).Fits (n+2) m := o.fitsStep (by omega) (by omega) (by omega)
  simp only [advance, Fits, obj, num] at a b c ⊢
  omega

theorem fitSteps (o : Op) (hf : f < n) (hx : x < n) (hy : y < n) :
    (o.steps f x y).Fits n m := by
  have a : (belongsAt 1 (y+2)).Fits (n+2) m := fitBelongs (by omega) (by omega)
  have b : (entry (f+2) 1 0).Fits (n+2) m := Relation.entry.fits (by omega) (by omega) (by omega)
  have c : (o.advance (f+2) (x+2) 1 0).Fits (n+2) m :=
    o.fitAdvance (by omega) (by omega) (by omega) (by omega)
  simp only [steps, all, imp, Fits, obj, num] at a b c ⊢
  omega

theorem fitShortfall (o : Op) (hf : f < n) (hx : x < n) (hy : y < n)
    (hp : width p ≤ m) (hj : width j ≤ m) (hi : width i ≤ m) :
    (o.shortfall f x y p j i).Fits n m := by
  have a : (represents p x).Fits n m := fitRep hp hx
  have b : (represents j y).Fits n m := fitRep hj hy
  have c : (o.base f x).Fits n m := o.fitBase hf hx
  have d : (o.steps f x y).Fits n m := o.fitSteps hf hx hy
  have e : (located f i (o.result p i)).Fits n m := fitLocated hf hi (o.fitsResult hp hi)
  simp only [shortfall, premises, within, either, Fits, obj, num, Nat.max_le] at a b c d e ⊢
  exact ⟨⟨⟨a.1,b.1,c.1,d.1⟩,⟨Nat.zero_le _,Nat.zero_le _⟩,e.1⟩,
    ⟨a.2,b.2,c.2,d.2⟩,⟨⟨hi,hj⟩,⟨hi,hj⟩⟩,e.2⟩

theorem subBase (o : Op) (σ : Nat → Num) (f x : Nat) :
    (o.base f x).substN σ = o.base f x := by
  have a (i : Nat) : (vacant i).substN σ = vacant i :=
    substEmbed σ (ZF.Bisimulation.templates.translate (ZF.Omega.zero i))
  cases o <;> simp only [base, start, substN, a, entry, Relation.test, sameAt, substEmbed]

theorem subSteps (o : Op) (σ : Nat → Num) (f x y : Nat) :
    (o.steps f x y).substN σ = o.steps f x y := by
  have a (i j : Nat) : (successor i j).substN σ = successor i j :=
    substEmbed σ (ZF.Bisimulation.templates.translate (ZF.Omega.successor j i))
  cases o <;> simp only [steps, all, imp, advance, step, substN, a, entry, Relation.test,
    belongsAt, substEmbed]

theorem subShortfall (o : Op) (σ : Nat → Num) (f x y : Nat) (p j i : Num) :
    (o.shortfall f x y p j i).substN σ =
    o.shortfall f x y (subTerm σ p) (subTerm σ j) (subTerm σ i) := by
  simp only [shortfall, premises, within, either, substN, substRep, subBase, subSteps,
    subLocated, subResult]

def atLimit (a : represents p x ∈ Γ) (b : represents j y ∈ Γ)
    (l : o.base f x ∈ Γ) (s : o.steps f x y ∈ Γ)
    (bad : (located f j (o.result p j)).neg ∈ Γ)
    (ok : (o.shortfall f x y p j j).neg ∈ Γ) : Der n m Γ := by
  unfold shortfall premises at ok
  apply split ok
  · apply split (List.mem_cons_self ..)
    · exact clash (tail a) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (List.mem_cons_of_mem _ (tail b)) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (tail (tail l)) (List.mem_cons_self ..)
    · exact clash (tail (tail s)) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · apply doubleNeg (A := conj (lt j j).neg (numEq j j).neg) (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    exact calculate (.refl j) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact clash (tail bad) (List.mem_cons_self ..)

def atEarlier (a : o.premises f x y p j ∈ Γ) (small : lt k j ∈ Γ)
    (ih : (o.shortfall f x y p j k).neg ∈ Γ)
    (next : Der n m (located f k (o.result p k) :: Γ)) : Der n m Γ := by
  unfold shortfall at ih
  apply split ih
  · exact clash (List.mem_cons_of_mem _ a) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · apply doubleNeg (A := conj (lt k j).neg (numEq k j).neg) (List.mem_cons_self ..)
    apply unpack (List.mem_cons_self ..)
    exact clash (List.mem_cons_of_mem _ (tail (tail small))) (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun t => tail t))

end TimeTravelZF.Aux.Trace.Op
