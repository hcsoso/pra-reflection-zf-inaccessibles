import TimeTravelZF.BoundaryScreen
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open Power Agreement
open TimeTravelZF.Aux.Union (tail)

def powerBody (p a : Nat) := all ((belongsAt 0 (p+1)).iff (incl 0 (a+1)))
def localPower (a u : Nat) := ex (conj (belongsAt 0 (u+1)) (powerBody 0 (a+1)))

theorem renameBody (σ : Nat → Nat) (p a : Nat) :
    (powerBody p a).rename σ = powerBody (σ p) (σ a) := by
  simp only [powerBody,all,F.iff,imp,rename,renameBelongs,renameIncl]
  rfl

theorem renameLocal (σ : Nat → Nat) (a u : Nat) :
    (localPower a u).rename σ = localPower (σ a) (σ u) := by
  simp only [localPower,rename,renameBelongs,renameBody]
  rfl

/-- The reverse implication tests arbitrary ambient subsets. Only the
representative built by Power.backward must lie below the intermediate roof. -/
def testPower (r : roof 1 ∈ Γ) (lt : prec 2 1 ∈ Γ) (h : screen 0 1 2 ∈ Γ)
    (bad : (powerBody 0 2).neg ∈ Γ) : Der (n+3) m Γ := by
  unfold powerBody at bad
  apply denyAll bad
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact forward (x := 0) (p := 1) (b := 2) (a := 3) (by omega)
      (tail (tail (upMem h))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact backward (x := 0) (p := 1) (b := 2) (a := 3) (by omega) (by omega)
      (by omega) (by omega) (tail (tail (upMem h))) (tail (tail (upMem r)))
      (tail (tail (upMem lt))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def usePower (hu : u < n+3) (ru : roof u ∈ Γ) (low : prec 0 u ∈ Γ)
    (r : roof 1 ∈ Γ) (lt : prec 2 1 ∈ Γ) (h : screen 0 1 2 ∈ Γ)
    (bad : (localPower 2 u).neg ∈ Γ) : Der (n+3) m Γ := by
  unfold localPower at bad
  apply instanceAt (i := 0) (Nat.succ_pos _) bad
  simp only [inst,rename,renameBelongs,renameBody,ZF.push_zero,ZF.push_succ,id_eq]
  apply split (A := belongsAt 0 u) (B := powerBody 0 2) (List.mem_cons_self ..)
  · exact intoRoof (Nat.succ_pos _) hu (tail ru) (tail low) (List.mem_cons_self ..)
  exact testPower (tail r) (tail lt) (tail h) (List.mem_cons_self ..)

def lowPower (hu : u < n+1) (r : roof u ∈ Γ) (hr : localRoofs u ∈ Γ)
    (low : prec 0 u ∈ Γ) (bad : (localPower 0 u).neg ∈ Γ) : Der (n+1) m Γ := by
  apply withHigher (Nat.succ_pos _) hr low
  apply withScreen (u := u+1) (by omega) (tail (List.mem_cons_of_mem _ (upMem r)))
    (List.mem_cons_self ..)
  have no : (localPower 2 (u+2)).neg ∈ (Γ.map lift).map lift := by
    have h := upMem (upMem bad)
    simp only [lift,rename,renameLocal] at h
    exact h
  exact usePower (u := u+2) (by omega)
    (tail (tail (List.mem_cons_of_mem _ (upMem (upMem r)))))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (tail (tail (List.mem_cons_self ..)))
    (List.mem_cons_self ..) (tail (tail (List.mem_cons_of_mem _ no)))
end TimeTravelZF.Aux.Boundary
