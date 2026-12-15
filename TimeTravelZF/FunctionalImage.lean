import TimeTravelZF.AuxCollection

/-! The source uniqueness clause chooses a distinguished output first.
Two other outputs are both equivalent to that one. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Image
open F Der Agreement TimeTravelZF.Aux.Relation
open TimeTravelZF.Aux.Union (tail)

def unique (D : ZF.Formula) (u r : Nat) :=
  all ((atPair D (u+1) 0 (r+1)).imp (sameAt 0 1))

def functional (D : ZF.Formula) (a r : Nat) :=
  all ((belongsAt 0 (a+1)).imp
    (ex (conj (atPair D 1 0 (r+2)) (unique D 1 (r+2)))))

variable {n m u v y a r : Nat} {D : ZF.Formula} {Γ : Ctx}

private theorem moveSame (σ : Nat → Nat) (i j : Nat) :
    (sameAt i j).rename σ = sameAt (σ i) (σ j) := by
  unfold sameAt
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]

theorem liftFunctional (D : ZF.Formula) (a r : Nat) :
    (functional D a r).lift = functional D (a+1) (r+1) := by
  have e : ZF.up (ZF.up Nat.succ) ∘ args 1 0 (r+2) = args 1 0 (r+3) := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  have f : ZF.up (ZF.up (ZF.up Nat.succ)) ∘ args 2 0 (r+3) = args 2 0 (r+4) := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  simp only [functional, unique, all, imp, lift, rename, renameBelongs, moveSame, atPair,
    embed_rename, ZF.Formula.rename_comp, e, f]
  rfl

theorem upFunctional {B C : F} (h : functional D a r ∈ Γ) :
    functional D (a+1) (r+1) ∈ B :: C :: Γ.map lift := by
  rw [← liftFunctional]
  exact upTwo h

theorem upPair {B C : F} (h : atPair D u y r ∈ Γ) :
    atPair D (u+1) (y+1) (r+1) ∈ B :: C :: Γ.map lift := by
  rw [← liftAt]
  exact upTwo h

def identify (hy : y < n) (law : unique D u r ∈ Γ) (pos : atPair D u y r ∈ Γ)
    (next : Der n m (sameAt y 0 :: Γ)) : Der n m Γ := by
  unfold unique at law
  apply useAll hy law
  have e : ((atPair D (u+1) 0 (r+1)).imp (sameAt 0 1)).inst y =
      (atPair D u y r).imp (sameAt y 0) := by
    have raw : (sameAt 0 1).inst y = sameAt y 0 := by
      unfold sameAt inst
      rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]
      rfl
    change ((atPair D (u+1) 0 (r+1)).inst y).imp ((sameAt 0 1).inst y) = _
    rw [Collection.instantiateOutput, raw]
  rw [e]
  apply useImp (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  refine keep ?_ next
  intro X hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun h => List.mem_cons_of_mem _ h))

theorem specialize (D : ZF.Formula) (u a r : Nat) :
    ((belongsAt 0 (a+1)).imp
      (ex (conj (atPair D 1 0 (r+2)) (unique D 1 (r+2))))).inst u =
    (belongsAt u a).imp (ex (conj (atPair D (u+1) 0 (r+1)) (unique D (u+1) (r+1)))) := by
  have e : ZF.up (ZF.push u id) ∘ args 1 0 (r+2) = args (u+1) 0 (r+1) := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  have f : ZF.up (ZF.up (ZF.push u id)) ∘ args 2 0 (r+3) = args (u+2) 0 (r+2) := by
    funext t
    match t with | 0 | 1 | _+2 => rfl
  simp only [unique, all, imp, inst, rename, renameBelongs, moveSame, atPair,
    embed_rename, ZF.Formula.rename_comp, e, f]
  rfl

def coincide (hu : u < n) (hy : y < n) (hv : v < n)
    (law : functional D a r ∈ Γ) (member : mem u a ∈ Γ)
    (first : atPair D u y r ∈ Γ) (second : atPair D u v r ∈ Γ)
    (bad : (sameAt y v).neg ∈ Γ) : Der n m Γ := by
  unfold functional at law
  apply useAll hu law
  rw [specialize]
  apply split (List.mem_cons_self ..)
  · exact rawBelongs hu (tail member) (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  apply openBoth (List.mem_cons_self ..)
  apply identify (u := u+1) (y := y+1) (r := r+1) (D := D) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (upPair (List.mem_cons_of_mem _ (tail first)))
  apply identify (u := u+1) (y := v+1) (r := r+1) (D := D) (by omega)
    (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (upPair (List.mem_cons_of_mem _ (tail second))))
  exact sameJoin (a := y+1) (b := 0) (c := v+1) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (tail (moreNotSame (List.mem_cons_of_mem _ (tail bad))))

end TimeTravelZF.Aux.Image
