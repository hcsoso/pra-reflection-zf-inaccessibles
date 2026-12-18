import TimeTravelZF.BoundaryGraph
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open ZF.Bisimulation Agreement
open TimeTravelZF.Aux.Union (tail)
variable {a f q : Nat}

def rawAnswer (x q f : Nat) := ex (conj (mem 0 (q+1)) (graph (x+1) 0 (f+1)))
def lowHit (x u f : Nat) := ex (conj (prec 0 (u+1)) (graph (x+1) 0 (f+1)))
def bound (a u q f : Nat) :=
  neg (ex (conj (mem 0 (a+1)) (conj (lowHit 0 (u+1) (f+1)) (rawAnswer 0 (q+1) (f+1)).neg)))

theorem renameRaw (σ : Nat → Nat) (x q f : Nat) :
    (rawAnswer x q f).rename σ = rawAnswer (σ x) (σ q) (σ f) := by
  simp only [rawAnswer,rename,renameGraph]
  rfl

theorem renameHit (σ : Nat → Nat) (x u f : Nat) :
    (lowHit x u f).rename σ = lowHit (σ x) (σ u) (σ f) := by
  simp only [lowHit,rename,renameGraph]
  rfl

theorem renameBound (σ : Nat → Nat) (a u q f : Nat) :
    (bound a u q f).rename σ = bound (σ a) (σ u) (σ q) (σ f) := by
  simp only [bound,rename,renameRaw,renameHit]
  rfl

def rawToAnswer (yes : rawAnswer x q f ∈ Γ) (no : (answer x q f).neg ∈ Γ) :
    Der n m Γ := by
  unfold rawAnswer at yes
  unfold answer at no
  apply share yes no
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (tail (List.mem_cons_self ..))
  · exact rawBelongs (i := 0) (j := q+1) (Nat.succ_pos _)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact clash (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def useBound (hx : x < n) (h : bound a u q f ∈ Γ) (member : mem x a ∈ Γ)
    (hit : lowHit x u f ∈ Γ) (no : (answer x q f).neg ∈ Γ) : Der n m Γ := by
  unfold bound at h
  apply instanceAt hx h
  simp only [inst,rename,renameHit,renameRaw,ZF.push_zero,ZF.push_succ,id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (tail member) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (List.mem_cons_of_mem _ (tail hit)) (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  exact rawToAnswer (List.mem_cons_self ..) (tail (tail no))

/-- The graph witness can be replaced by any equivalent low representative.
The graph parameter itself can be above the boundary. -/
def lowerHit (hx : x < n) (hu : u < n) (hf : f < n)
    (yes : answer x u f ∈ Γ) (no : (lowHit x u f).neg ∈ Γ) : Der n m Γ := by
  unfold answer at yes
  apply openBoth yes
  apply representative (u := u+1) (x := 0) (by omega) (List.mem_cons_self ..)
  have denied := upMem (upMem no)
  simp only [lift,rename,renameHit] at denied
  unfold lowHit at denied
  apply instanceAt (i := 0) (Nat.succ_pos _) (tail (tail denied))
  simp only [inst,rename,renameGraph,ZF.push_zero,ZF.push_succ,id_eq]
  apply split (List.mem_cons_self ..)
  · exact clash (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  have old : (graph (x+1) 0 (f+1)).lift = graph (x+2) 1 (f+2) := renameGraph _ _ _ _
  rw [old]
  exact outputGraph.change (i := 1) (j := 0) (q := x+2) (f := f+2)
    (by omega) (by omega) (by omega) (by omega)
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)
end TimeTravelZF.Aux.Boundary
