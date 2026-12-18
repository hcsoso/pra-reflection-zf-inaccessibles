import TimeTravelZF.BoundaryTheoryQuote
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

def image (A : ZF.Formula) := embed (ZF.Bisimulation.templates.translate A)

def transit (u : Nat) :=
  all (all ((belongsAt 0 1).imp ((belongsAt 1 (u+2)).imp (belongsAt 0 (u+2)))))

theorem transitEq (u : Nat) : image (ZF.Boundary.transitiveAt u) = transit u := rfl

/-- A low raw representative can be used even if the original object
is outside the boundary. No constraint is imposed on that object. -/
def representative (hu : u < n) (h : belongsAt x u ∈ Γ)
    (next : Der (n+1) m (prec 0 (u+1) :: sameAt (x+1) 0 :: Γ.map lift)) :
    Der n m Γ := by
  apply openBelongs h
  have fit : (prec 0 (u+1)).Fits (n+1) m := by simp only [Fits,obj,num]; omega
  refine cut fit ?_ (edge (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
  refine keep ?_ next
  intro A ha
  rcases List.mem_cons.mp ha with rfl | rest
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)

def intoRoof (hx : x < n) (hu : u < n) (r : roof u ∈ Γ) (low : prec x u ∈ Γ)
    (bad : (belongsAt x u).neg ∈ Γ) : Der n m Γ := by
  have fit : (mem x u).Fits n m := by simp only [Fits,obj,num]; omega
  refine cut fit (rawBelongs hx (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)) ?_
  exact cover (List.mem_cons_of_mem _ r) (List.mem_cons_of_mem _ low) (List.mem_cons_self ..)

def inside (hu : u < n) (r : roof u ∈ Γ) (low : prec y u ∈ Γ)
    (h : belongsAt x y ∈ Γ) (bad : (belongsAt x u).neg ∈ Γ) (hy : y < n) : Der n m Γ := by
  apply openBelongs h
  have fit : (mem 0 (u+1)).Fits (n+1) m := by simp only [Fits,obj,num]; omega
  refine cut fit ?_ ?_
  · apply denyBelongs (i := x+1) (j := u+1) (Nat.succ_pos _)
      (List.mem_cons_of_mem _ (moreDenied bad)) (List.mem_cons_self ..)
    exact clash (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)
  · have le : (prec 0 (u+1)).Fits (n+1) m := by simp only [Fits,obj,num]; omega
    refine cut le ?_ ?_
    · exact cover (b := u+1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (upTwo r)))
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact memberBelow (i := y+1) (p := u+1) (by omega)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (upTwo low))) (List.mem_cons_self ..)

def chain (hx : x < n) (hy : y < n) (hu : u < n) (r : roof u ∈ Γ)
    (xy : belongsAt x y ∈ Γ) (yu : belongsAt y u ∈ Γ)
    (bad : (belongsAt x u).neg ∈ Γ) : Der n m Γ := by
  apply representative hu yu
  refine cut (fitBelongs (Nat.succ_lt_succ hx) (Nat.succ_pos _)) ?_ ?_
  · exact inside (u := u+1) (x := x+1) (y := 0) (by omega)
      (List.mem_cons_of_mem _ (upTwo r)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (moreDenied bad)) (by omega)
  · have left : (belongsAt (x+1) (y+1)) ∈ (Γ.map lift) := by
      rw [← liftBelongs]
      exact upMem xy
    exact transportRight (i := x+1) (j := y+1) (l := 0) (by omega) (by omega) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ left)))
      (List.mem_cons_self ..)

def transitive (hu : u < n) (r : roof u ∈ Γ) (bad : (transit u).neg ∈ Γ) :
    Der n m Γ := by
  unfold transit at bad
  apply denyAll bad
  apply denyAll (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h : roof (u+2) ∈ (Γ.map lift).map lift := upMem (upMem r)
  exact chain (x := 0) (y := 1) (u := u+2) (by omega) (by omega) (by omega)
    (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ h))))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
end TimeTravelZF.Aux.Boundary
