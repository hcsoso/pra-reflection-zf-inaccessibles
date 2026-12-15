import TimeTravelZF.InterpretedReplacement

/-! Elementary number calculations used by the row proof. In particular
the predecessor split is on the gap witness, not on the row index. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

theorem widthNext (t : Num) {m : Nat} (h : width t ≤ m) :
    width (subTerm nextVar t) ≤ m+1 := by
  induction t <;> simp_all [width, subTerm, nextVar] <;> omega

theorem reopenTerm (a t : Num) :
    subTerm (ZF.push a Signed.Term.var) (subTerm nextVar t) = t := by
  induction t <;> simp_all [subTerm, nextVar]

theorem substEmbed (σ : Nat → Num) (A : ZF.Formula) :
    (embed A).substN σ = embed A := by
  induction A <;> simp_all [embed, substN]

theorem upN {Γ : Ctx} {A : F} (h : A ∈ Γ) : A.liftN ∈ Γ.map liftN :=
  List.mem_map_of_mem h

theorem upN2 {Γ : Ctx} {A B C : F} (h : A ∈ Γ) : A.liftN ∈ B :: C :: Γ.map liftN :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (upN h))

def Calculation.weaken {Γ Δ : Ctx} {a b : Num} (d : Calculation Γ a b)
    (sub : ∀ A ∈ Γ, A ∈ Δ) : Calculation Δ a b :=
  match d with
  | .hyp h => .hyp (sub _ h)
  | .refl a => .refl a
  | .symm p => .symm (p.weaken sub)
  | .trans l r => .trans (l.weaken sub) (r.weaken sub)
  | .succ p => .succ (p.weaken sub)
  | .inject p => .inject (p.weaken sub)
  | .add l r => .add (l.weaken sub) (r.weaken sub)
  | .mul l r => .mul (l.weaken sub) (r.weaken sub)
  | .addZero a => .addZero a
  | .addSucc a b => .addSucc a b
  | .mulZero a => .mulZero a
  | .mulSucc a b => .mulSucc a b

namespace Der
open TimeTravelZF.Aux.Union (tail)
variable {n m : Nat} {Γ : Ctx} {i j z : Num}

def withOrder (hi : width i ≤ m) (hj : width j ≤ m)
    (next : Der n m ((lt i j).iff (gap i j) :: Γ)) : Der n m Γ := by
  have ti := widthNext i hi
  have tj := widthNext j hj
  have fit : ((lt i j).iff (gap i j)).Fits n m := by
    simp only [gap, F.iff, imp, Fits, obj, num, width]
    omega
  exact cut fit next (order hi hj (List.mem_cons_self ..))

def openGap (hi : width i ≤ m) (hj : width j ≤ m) (h : lt i j ∈ Γ)
    (next : Der n (m+1) (numEq (.add (subTerm nextVar i) (.succ (.var 0)))
      (subTerm nextVar j) :: Γ.map liftN)) : Der n m Γ := by
  apply withOrder hi hj
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
  unfold gap
  apply witnessN (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (tail old)

def putGap (hi : width i ≤ m) (hj : width j ≤ m) (hz : width z ≤ m)
    (proof : Calculation Γ (.add i (.succ z)) j) (bad : (lt i j).neg ∈ Γ) : Der n m Γ := by
  apply withOrder hi hj
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · unfold gap
    apply instanceN hz (List.mem_cons_self ..)
    simp only [instN, substN, subTerm, reopenTerm, ZF.push_zero]
    exact calculate (proof.weaken (fun _ h => tail (tail (List.mem_cons_of_mem _ h))))
      (List.mem_cons_self ..)
  · exact clash (A := (lt i j).neg) (by simp [bad]) (List.mem_cons_self ..)

def noBelowZero (hi : width i ≤ m) (h : lt i .zero ∈ Γ) : Der n m Γ := by
  apply openGap hi (Nat.zero_le _) h
  exact nonzero ((Calculation.addSucc (subTerm nextVar i) (.var 0)).symm.trans
    (.hyp (List.mem_cons_self ..)))

def belowNext (hi : width i ≤ m) (bad : (lt i (.succ i)).neg ∈ Γ) : Der n m Γ :=
  putGap (j := .succ i) hi hi (z := .zero) (Nat.zero_le _)
    ((Calculation.addSucc i .zero).trans (.succ (.addZero i))) bad

def belowStep (hi : width i ≤ m) (hj : width j ≤ m) (h : lt j i ∈ Γ)
    (bad : (lt j (.succ i)).neg ∈ Γ) : Der n m Γ := by
  apply openGap hj hi h
  exact putGap (widthNext j hj) (j := .succ (subTerm nextVar i)) (widthNext i hi)
    (z := .succ (.var 0)) (by simp [width])
    ((Calculation.addSucc _ _).trans (.succ (.hyp (List.mem_cons_self ..))))
    (List.mem_cons_of_mem _ (upN bad))

def splitNext (hi : width i ≤ m) (hj : width j ≤ m) (h : lt j (.succ i) ∈ Γ)
    (neq : (numEq j i).neg ∈ Γ) (bad : (lt j i).neg ∈ Γ) : Der n m Γ := by
  apply openGap (j := .succ i) hj hi h
  have fit : (predecessor (.var 0)).Fits n (m+1) := by
    simp [predecessor, Fits, num, obj, width, subTerm, nextVar]
  refine cut fit ?_ (pred (by simp [width]) (List.mem_cons_self ..))
  unfold predecessor
  apply casesOr (List.mem_cons_self ..)
  · let J := subTerm nextVar j
    refine calculate ?_ (List.mem_cons_of_mem _ (tail (upN neq)))
    exact ((Calculation.addZero J).symm.trans
      (.add (.refl J) (.symm (.hyp (List.mem_cons_self ..))))).trans
      (.inject ((Calculation.addSucc J (.var 0)).symm.trans (.hyp (tail (List.mem_cons_self ..)))))
  · apply witnessN (List.mem_cons_self ..)
    let J := subTerm nextVar (subTerm nextVar j)
    apply putGap (widthNext _ (widthNext j hj)) (widthNext _ (widthNext i hi))
      (z := .var 0) (by simp [width])
    · exact .trans (.add (.refl J) (.symm (.hyp (List.mem_cons_self ..))))
        (.inject ((Calculation.addSucc J (.var 1)).symm.trans
          (.hyp (List.mem_cons_of_mem _ (upN (tail (List.mem_cons_self ..)))))))
    · exact List.mem_cons_of_mem _ (upN (List.mem_cons_of_mem _ (tail (upN bad))))

end Der
end TimeTravelZF.Aux
