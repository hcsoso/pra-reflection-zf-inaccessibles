import TimeTravelZF.ExtendedGraph

/-! Pairing in the interpreted language supplies the three witnesses
for Kuratowski's construction. Only the outer witness escapes. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Trace
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {n m x y s t p f r z : Nat} {Γ : Ctx}

def withPair (hx : x < n) (hy : y < n)
    (next : Der (n+1) m (Relation.pair.test (x+1) (y+1) 0 :: Γ.map lift)) : Der n m Γ := by
  have sc : ZF.pairing.Scoped n := by simp [ZF.pairing]
  have fit := embed_fits (ZF.Bisimulation.templates.preservesScope sc) m
  refine cut fit ?_ (Interpreted.pairing (List.mem_cons_self ..))
  apply useAll (A := all (ex (Relation.pair.test 2 1 0))) hx (List.mem_cons_self ..)
  simp only [inst, all, rename, Relation.renameTest, ZF.push_zero, ZF.up_zero, ZF.up_succ]
  apply useAll (A := ex (Relation.pair.test (x+2) 1 0)) hy (List.mem_cons_self ..)
  simp only [inst, rename, Relation.renameTest, ZF.push_zero, ZF.push_succ, ZF.up_zero,
    ZF.up_succ, id_eq]
  apply witness (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  simp only [List.map_cons]
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ (tail q)))

def assemble (hs : s < n) (ht : t < n)
    (single : Relation.pair.test x x s ∈ Γ) (both : Relation.pair.test x y t ∈ Γ)
    (outer : Relation.pair.test s t p ∈ Γ) (bad : (Relation.ordered.test x y p).neg ∈ Γ) :
    Der n m Γ := by
  let A := Relation.pair.test (x+2) (x+2) 1
  let B := Relation.pair.test (x+2) (y+2) 0
  let C := Relation.pair.test 1 0 (p+2)
  apply instanceAt (A := ex (conj A (conj B C))) hs bad
  apply instanceAt (A := (conj A (conj B C)).rename (ZF.up (ZF.push s id))) ht
    (List.mem_cons_self ..)
  simp only [A, B, C, inst, rename, Relation.renameTest, ZF.push_zero, ZF.push_succ,
    ZF.up_zero, ZF.up_succ, id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (A := Relation.pair.test x x s) (by simp [single]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := Relation.pair.test x y t) (by simp [both]) (List.mem_cons_self ..)
  · exact clash (A := Relation.pair.test s t p) (by simp [outer]) (List.mem_cons_self ..)

def orderedExists (hx : x < n) (hy : y < n)
    (bad : (ex (Relation.ordered.test (x+1) (y+1) 0)).neg ∈ Γ) : Der n m Γ := by
  apply withPair hx hx
  apply withPair (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
  apply withPair (x := 1) (y := 0) (by omega) (by omega)
  have deny := upMem (upMem (upMem bad))
  simp only [lift, rename, Relation.renameTest, ZF.up_succ, ZF.up_zero] at deny
  simp only [List.map_cons]
  apply instanceAt (A := Relation.ordered.test (x+4) (y+4) 0) (Nat.succ_pos _)
    (List.mem_cons_of_mem _ (tail deny))
  simp only [inst, Relation.renameTest, ZF.push_succ, ZF.push_zero, id_eq]
  simp only [lift, Relation.renameTest]
  exact assemble (s := 2) (t := 1) (p := 0) (x := x+3) (y := y+3) (by omega) (by omega)
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def withOrdered (hx : x < n) (hy : y < n)
    (next : Der (n+1) m (Relation.ordered.test (x+1) (y+1) 0 :: Γ.map lift)) : Der n m Γ := by
  have fit : (ex (Relation.ordered.test (x+1) (y+1) 0)).Fits n m := by
    have a : (Relation.ordered.test (x+1) (y+1) 0).Fits (n+1) m :=
      Relation.ordered.fits (by omega) (by omega) (by omega)
    simp only [Fits, obj, num] at a ⊢
    omega
  refine cut fit ?_ (orderedExists hx hy (List.mem_cons_self ..))
  apply witness (List.mem_cons_self ..)
  refine keep ?_ next
  intro X h
  exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun q => List.mem_cons_of_mem _ q))

def withExtension (hf : f < n) (hr : r < n) (hy : y < n) (hz : z < n)
    (old : graph f r ∈ Γ) (step : successor y r ∈ Γ)
    (next : ∀ {Δ : Ctx}, Extension (n+2) Δ (f+2) 0 1 (r+2) (y+2) (z+2) →
      (∀ A ∈ Γ, A.lift.lift ∈ Δ) → Der (n+2) m Δ) : Der n m Γ := by
  apply withOrdered hy hz
  apply withAdded (Nat.succ_lt_succ hf) (p := 0) (by omega)
  simp only [List.map_cons, Relation.liftTest]
  apply next
  · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [← liftGraph, ← liftGraph]; exact upTwo (upMem old),
      moreSucc (by rw [← liftSuccessor]; exact upMem step),
      List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩
  · exact fun _ h => upTwo (upMem h)

end TimeTravelZF.Aux.Trace
