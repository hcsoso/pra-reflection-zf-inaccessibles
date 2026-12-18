import TimeTravelZF.BoundaryLow
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open Power
open TimeTravelZF.Aux.Union (tail)

/-- The only roof request below U has one input. -/
def higher (a u : Nat) := ex (conj (prec 0 (u+1)) (conj (roof 0) (prec (a+1) 0)))
def localRoofs (u : Nat) := neg (ex (conj (prec 0 (u+1)) (higher 0 (u+1)).neg))

def withHigher (hi : i < n) (h : localRoofs u ∈ Γ) (low : prec i u ∈ Γ)
    (next : Der (n+1) m (prec 0 (u+1) :: roof 0 :: prec (i+1) 0 :: Γ.map lift)) :
    Der n m Γ := by
  unfold localRoofs at h
  apply instanceAt hi h
  apply split (A := prec i u) (B := (higher i u).neg) (List.mem_cons_self ..)
  · exact clash (tail low) (List.mem_cons_self ..)
  apply doubleNeg (A := higher i u) (List.mem_cons_self ..)
  apply openBoth (A := prec 0 (u+1)) (B := conj (roof 0) (prec (i+1) 0)) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons,List.map_cons] at hx ⊢
  rcases hx with rfl | rfl | rfl | old <;> simp_all only [true_or,or_true]

/-- In the context [p,b,a,...] the insertion law includes a bound
on the candidate subset. Membership in b already gives that bound. -/
def exactScreen (ap : prec 1 0 ∈ Γ)
    (law : Aux.law (test 0 (ZF.Formula.all ((ZF.Formula.mem 0 1).imp (.mem 0 3)))) ∈ Γ)
    (bad : (screen 0 1 2).neg ∈ Γ) : Der (n+3) m Γ := by
  let C := ZF.Formula.all ((ZF.Formula.mem 0 1).imp (.mem 0 3))
  change (exactMembers (test 0 C)).neg ∈ Γ at bad
  unfold Aux.law at law
  unfold exactMembers at bad
  apply compareAll law bad
  apply trim (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (A := mem 0 2) (B := (embed C).rename (ZF.up Nat.succ)) (List.mem_cons_self ..)
  have old : prec 2 1 ∈ Γ.map lift := upMem ap
  exact memberBelow (i := 2) (p := 1) (by omega) (List.mem_cons_self ..)
    (by simp [old]) (by simp)

def withScreen (hu : u < n+2) (r : roof u ∈ Γ) (low : prec 0 u ∈ Γ)
    (next : Der (n+3) m (screen 0 1 2 :: prec 0 (u+1) :: Γ.map lift)) :
    Der (n+2) m Γ := by
  let C := ZF.Formula.all ((ZF.Formula.mem 0 1).imp (.mem 0 3))
  have sc : (test 0 C).Scoped (n+3) := by simp [test,C]
  apply withInsert (Nat.succ_pos _) hu sc r low
  have fit : (screen 0 1 2).Fits (n+3) m := by
    simp only [screen,subset,all,F.iff,imp,Fits,obj,num]
    omega
  refine cut fit ?_ (exactScreen (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..))) (List.mem_cons_self ..))
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact List.mem_cons_self ..
  rcases List.mem_cons.mp h with rfl | h
  · exact tail (List.mem_cons_self ..)
  · exact tail (tail h)
end TimeTravelZF.Aux.Boundary
