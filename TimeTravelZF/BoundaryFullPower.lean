import TimeTravelZF.BoundaryPower
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open ZF.Bisimulation TimeTravelZF.Aux.Relation
open TimeTravelZF.Aux.Union (tail)

def powerMatrix : ZF.Formula :=
  .ex (.conj (.mem 0 2) (ZF.Formula.all ((ZF.Formula.mem 0 1).iff
    (ZF.Formula.all ((ZF.Formula.mem 0 1).imp (.mem 0 3))))))

theorem matrixAt (x u : Nat) :
    atPair (templates.translate powerMatrix) x u 0 = localPower x u := by
  rw [atPair, ← embed_rename]
  change (localPower 0 1).rename _ = _
  rw [renameLocal]
  rfl

def replacePower (hu : u < n) (hi : i < n) (hj : j < n)
    (eq : sameAt i j ∈ Γ) (no : (localPower i u).neg ∈ Γ)
    (next : Der n m ((localPower j u).neg :: Γ)) : Der n m Γ := by
  have sc : powerMatrix.Scoped 2 := by simp [powerMatrix]
  have hs := Image.slotsFit (k := 0) (r := 0) hj hu (Nat.zero_le n)
  have ht := Image.slotsFit (k := 0) (r := 0) hi hu (Nat.zero_le n)
  have fit := embed_fits (ZF.Formula.scoped_rename (templates.preservesScope sc) hs) m
  change (atPair (templates.translate powerMatrix) j u 0).Fits n m at fit
  rw [matrixAt] at fit
  refine cut fit ?_ next
  refine transportMatrix sc hs ht ?_ (List.mem_cons_of_mem _ eq) ?_ ?_
  · intro t _
    cases t with
    | zero => exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    | succ => exact Or.inl rfl
  · rw [← matrixAt j u]
    exact List.mem_cons_self ..
  · rw [← matrixAt i u] at no
    exact List.mem_cons_of_mem _ no

def fullPower (r : roof 0 ∈ Γ) (hr : localRoofs 0 ∈ Γ)
    (bad : (image ZF.Boundary.fullPower).neg ∈ Γ) : Der (n+1) m Γ := by
  apply denyAll (A := (belongsAt 0 1).imp (localPower 0 1)) bad
  apply denyImp (List.mem_cons_self ..)
  apply representative (u := 1) (x := 0) (by omega) (List.mem_cons_self ..)
  have no : (localPower 1 2).neg = (localPower 0 1).neg.lift := by
    simp only [lift,rename,renameLocal]
  apply replacePower (u := 2) (i := 1) (j := 0) (by omega) (by omega) (by omega)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by rw [no]; exact tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact lowPower (u := 2) (by omega)
    (tail (tail (tail (upMem (upMem r)))))
    (tail (tail (tail (upMem (upMem hr)))))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
end TimeTravelZF.Aux.Boundary
