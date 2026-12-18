import TimeTravelZF.BoundaryFullPower
set_option autoImplicit false
namespace TimeTravelZF.Aux.Boundary
open F Der
variable {n m i j u x y : Nat} {Γ : Ctx}

open TimeTravelZF.Aux.Union (tail)

/-- Both existential tests use exactly the same new object. -/
def share {A B : F} (yes : ex A ∈ Γ) (no : (ex B).neg ∈ Γ)
    (next : Der (n+1) m (B.neg :: A :: Γ.map lift)) : Der n m Γ := by
  apply witness yes
  apply instanceAt (A := B.rename (ZF.up Nat.succ)) (Nat.succ_pos _)
    (List.mem_cons_of_mem _ (upMem no))
  rw [cancel]
  exact next

def bankBelow := ex (conj (prec 0 1) (bank 0))
def hasInfinity := ex (conj (belongsAt 0 1) (Rows.inductiveSet 0))

def infinity (r : roof 0 ∈ Γ) (h : bankBelow ∈ Γ) (no : hasInfinity.neg ∈ Γ) :
    Der (n+1) m Γ := by
  unfold bankBelow at h
  unfold hasInfinity at no
  apply share h no
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (tail (List.mem_cons_self ..))
  · exact intoRoof (x := 0) (u := 1) (by omega) (by omega)
      (tail (tail (List.mem_cons_of_mem _ (upMem r))))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  · exact Rows.isInductive (b := 0) (by omega) (tail (List.mem_cons_self ..))
      (List.mem_cons_self ..)

/-- The remaining raw test C is the collection clause at slot zero. -/
def node (C : F) := conj (roof 0) (conj bankBelow (conj (localRoofs 0) C))
def tower (C : F) : Nat → F
  | 0 => node C
  | k+1 => conj (node C) (ex (conj (prec 0 1) (tower C k)))

def Collects (C : F) := ∀ {d m : Nat} {Δ : Ctx}, roof 0 ∈ Δ → C ∈ Δ →
  (image ZF.Boundary.collect).neg ∈ Δ → Der (d+1) m Δ

variable {C : F}

def closed (collects : Collects C) (h : node C ∈ Γ)
    (no : (image ZF.Boundary.closed).neg ∈ Γ) : Der (n+1) m Γ := by
  unfold node at h
  apply unpack h
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  change (conj (transit 0) (conj hasInfinity
    (conj (image ZF.Boundary.fullPower) (image ZF.Boundary.collect)))).neg ∈ Γ at no
  apply split (tail (tail (tail no)))
  · exact transitive (u := 0) (Nat.succ_pos _)
      (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact infinity (tail (tail (tail (List.mem_cons_self ..))))
      (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact fullPower (tail (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)
  · exact collects (tail (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)

def towerProof (collects : Collects C) (k : Nat) (h : tower C k ∈ Γ)
    (no : (image (ZF.Boundary.tower k)).neg ∈ Γ) : Der (n+1) m Γ := by
  induction k generalizing n Γ with
  | zero => exact closed collects h no
  | succ k ih =>
    rw [tower] at h
    change (conj (image ZF.Boundary.closed)
      (ex (conj (belongsAt 0 1) (image (ZF.Boundary.tower k))))).neg ∈ Γ at no
    apply unpack h
    apply split (tail no)
    · exact closed collects (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    apply unpack (A := roof 0) (B := conj bankBelow (conj (localRoofs 0) C))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    apply share (tail (tail (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
    apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    apply split (tail (List.mem_cons_self ..))
    · exact intoRoof (x := 0) (u := 1) (by omega) (by omega)
        (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    · exact ih (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def root (collects : Collects C) (k : Nat) :
    Der 0 0 [(image (.ex (ZF.Boundary.tower k))).neg, ex (tower C k)] := by
  apply share (A := tower C k) (B := image (ZF.Boundary.tower k))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact towerProof collects k (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
end TimeTravelZF.Aux.Boundary
