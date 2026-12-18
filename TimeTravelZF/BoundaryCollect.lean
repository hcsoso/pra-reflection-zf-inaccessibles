import TimeTravelZF.BoundaryLookup
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open ZF.Bisimulation Agreement
open TimeTravelZF.Aux.Union (tail)
variable {a f q : Nat}

def rawQ (a u f : Nat) :=
  ex (conj (prec 0 (u+1)) (conj (roof 0) (bound (a+1) (u+1) 0 (f+1))))
def localCollect (u : Nat) :=
  neg (ex (conj (prec 0 (u+1)) (all (rawQ 1 (u+2) 0)).neg))
def targetQ (a u f : Nat) :=
  ex (conj (belongsAt 0 (u+1)) (conj (transit 0) (sufficient (a+1) (u+1) 0 (f+1))))
def forGraphs (a u : Nat) := all (targetQ (a+1) (u+1) 0)

theorem renameRawQ (σ : Nat → Nat) (a u f : Nat) :
    (rawQ a u f).rename σ = rawQ (σ a) (σ u) (σ f) := by
  simp only [rawQ,rename,renameBound]
  rfl

theorem renameCollect (σ : Nat → Nat) (u : Nat) :
    (localCollect u).rename σ = localCollect (σ u) := by
  simp only [localCollect,all,rename,renameRawQ]
  rfl

theorem renameTargetQ (σ : Nat → Nat) (a u f : Nat) :
    (targetQ a u f).rename σ = targetQ (σ a) (σ u) (σ f) := by
  have t : (transit 0).rename (ZF.up σ) = transit 0 := by
    simp only [transit,all,imp,rename,renameBelongs]
    rfl
  simp only [targetQ,rename,renameBelongs,renameSufficient,t]
  rfl

theorem renameGraphs (σ : Nat → Nat) (a u : Nat) :
    (forGraphs a u).rename σ = forGraphs (σ a) (σ u) := by
  simp only [forGraphs,all,rename,renameTargetQ]
  rfl

def fromQ (hu : u < n) (hf : f < n) (r : roof u ∈ Γ)
    (h : rawQ a u f ∈ Γ) (no : (targetQ a u f).neg ∈ Γ) : Der n m Γ := by
  unfold rawQ at h
  unfold targetQ at no
  apply share h no
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (tail (tail (List.mem_cons_self ..)))
  · exact intoRoof (x := 0) (u := u+1) (by omega) (by omega)
      (tail (tail (tail (List.mem_cons_of_mem _ (upMem r)))))
      (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact transitive (u := 0) (Nat.succ_pos _) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact sufficientOfBound (u := u+1) (q := 0) (f := f+1) (by omega) (by omega) (by omega)
      (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)

def lowCollect (ha : a < n) (hu : u < n) (r : roof u ∈ Γ)
    (h : localCollect u ∈ Γ) (low : prec a u ∈ Γ) (no : (forGraphs a u).neg ∈ Γ) :
    Der n m Γ := by
  unfold localCollect at h
  apply instanceAt ha h
  simp only [inst,all,rename,renameRawQ,ZF.up_zero,ZF.up_succ,ZF.push_zero,ZF.push_succ,id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (tail low) (List.mem_cons_self ..)
  apply doubleNeg (A := all (rawQ (a+1) (u+1) 0)) (List.mem_cons_self ..)
  unfold forGraphs at no
  apply denyAll (List.mem_cons_of_mem _ (tail no))
  apply useAll (A := (rawQ (a+1) (u+1) 0).rename (ZF.up Nat.succ))
    (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [cancel]
  exact fromQ (u := u+1) (f := 0) (by omega) (by omega)
    (tail (tail (List.mem_cons_of_mem _ (upMem r))))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
end TimeTravelZF.Aux.Boundary
