import TimeTravelZF.BoundaryRawAnswer
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open ZF.Bisimulation Agreement
open TimeTravelZF.Aux.Union (tail)
variable {a f q : Nat}

theorem fitHit (hx : x < n) (hu : u < n) (hf : f < n) : (lowHit x u f).Fits n m := by
  have h := inputGraph.fits (m := m) (Nat.succ_lt_succ hx) (Nat.succ_pos _) (Nat.succ_lt_succ hf)
  change (graph (x+1) 0 (f+1)).Fits (n+1) m at h
  simp only [lowHit,Fits,obj,num] at h ⊢
  omega

def atRaw (hx : x < n) (hu : u < n) (hf : f < n)
    (h : bound a u q f ∈ Γ) (member : mem x a ∈ Γ)
    (hit : answer x u f ∈ Γ) (no : (answer x q f).neg ∈ Γ) : Der n m Γ := by
  refine cut (fitHit hx hu hf) ?_ ?_
  · exact useBound hx (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ member)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ no)
  · exact lowerHit hx hu hf (List.mem_cons_of_mem _ hit) (List.mem_cons_self ..)

def changeInput (hi : i < n) (hj : j < n) (hu : u < n) (hq : q < n) (hf : f < n)
    (h : bound a u q f ∈ Γ) (member : mem j a ∈ Γ) (eq : sameAt i j ∈ Γ)
    (hit : answer i u f ∈ Γ) (no : (answer i q f).neg ∈ Γ) : Der n m Γ := by
  refine cut (inputAnswer.fits hj hu hf) ?_ ?_
  · refine cut (inputAnswer.fits hj hq hf) ?_ ?_
    · exact inputAnswer.reverse hi hj hq hf (tail eq) (List.mem_cons_self ..) (tail no)
    · exact atRaw hj hu hf (tail h) (tail member)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact inputAnswer.change hi hj hu hf (List.mem_cons_of_mem _ eq)
      (List.mem_cons_of_mem _ hit) (List.mem_cons_self ..)

def lookup (hx : x < n) (hu : u < n) (hq : q < n) (hf : f < n)
    (h : bound a u q f ∈ Γ) (member : belongsAt x a ∈ Γ)
    (hit : answer x u f ∈ Γ) (no : (answer x q f).neg ∈ Γ) : Der n m Γ := by
  apply openBelongs member
  have b := upMem h
  have yes := upMem hit
  have bad := upMem no
  simp only [lift,rename,renameBound,renameAnswer] at b yes bad
  exact changeInput (i := x+1) (j := 0) (u := u+1) (q := q+1) (f := f+1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (tail b) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail yes) (tail bad)

def sufficient (a u q f : Nat) :=
  all ((belongsAt 0 (a+1)).imp ((answer 0 (u+1) (f+1)).imp (answer 0 (q+1) (f+1))))

theorem renameSufficient (σ : Nat → Nat) (a u q f : Nat) :
    (sufficient a u q f).rename σ = sufficient (σ a) (σ u) (σ q) (σ f) := by
  simp only [sufficient,all,imp,rename,renameBelongs,renameAnswer]
  rfl

def sufficientOfBound (hu : u < n) (hq : q < n) (hf : f < n)
    (h : bound a u q f ∈ Γ) (no : (sufficient a u q f).neg ∈ Γ) : Der n m Γ := by
  unfold sufficient at no
  apply denyAll no
  apply denyImp (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have b := upMem h
  rw [lift,renameBound] at b
  exact lookup (x := 0) (a := a+1) (u := u+1) (q := q+1) (f := f+1)
    (by omega) (by omega) (by omega) (by omega)
    (tail (tail (List.mem_cons_of_mem _ b))) (tail (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
end TimeTravelZF.Aux.Boundary
