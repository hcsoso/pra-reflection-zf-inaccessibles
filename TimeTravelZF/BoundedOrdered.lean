import TimeTravelZF.BoundedPairs

/-! Two covers suffice for all ordered pairs from a given domain.
Their choice precedes that of the coordinates. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Der
open F
variable {n m x y p s t v c d : Nat} {Γ : Ctx}

def putOrdered (hs : s < n) (ht : t < n) (single : pairAt x x s ∈ Γ)
    (both : pairAt x y t ∈ Γ) (outer : pairAt s t p ∈ Γ)
    (bad : (orderedAt x y p).neg ∈ Γ) : Der n m Γ := by
  let A := pairAt (x+2) (x+2) 1
  let B := pairAt (x+2) (y+2) 0
  let C := pairAt 1 0 (p+2)
  apply instanceAt (A := ex (conj A (conj B C))) hs bad
  apply instanceAt (A := (conj A (conj B C)).rename (ZF.up (ZF.push s id))) ht
    (List.mem_cons_self ..)
  apply split (A := pairAt x x s) (B := (pairAt x y t).conj (pairAt s t p))
    (List.mem_cons_self ..)
  · exact clash (A := pairAt x x s) (by simp [single]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := pairAt x y t) (by simp [both]) (List.mem_cons_self ..)
  · exact clash (A := pairAt s t p) (by simp [outer]) (List.mem_cons_self ..)

private def putBounded (hp : p < n) (hs : s < n) (ht : t < n)
    (single : pairAt x x s ∈ Γ) (both : pairAt x y t ∈ Γ) (outer : pairAt s t p ∈ Γ)
    (member : mem p d ∈ Γ) (bad : (boundedOrdered x y d).neg ∈ Γ) : Der n m Γ := by
  unfold boundedOrdered at bad
  apply instanceAt hp bad
  apply split (A := mem p d) (B := orderedAt x y p) (List.mem_cons_self ..)
  · exact clash (A := mem p d) (by simp [member]) (List.mem_cons_self ..)
  · exact putOrdered hs ht (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ single))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ both))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ outer)) (List.mem_cons_self ..)

private theorem retained {A B C : F} (h : A ∈ Γ) : A.lift ∈ B :: C :: Γ.map lift :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := lift) h))

def getBoundedOrdered (hx : x < n) (hy : y < n) (hc : c < n) (hd : d < n)
    (inner : covers c v ∈ Γ) (outer : covers d c ∈ Γ) (mx : mem x v ∈ Γ)
    (my : mem y v ∈ Γ) (bad : (boundedOrdered x y d).neg ∈ Γ) : Der n m Γ := by
  apply choosePair hx hx hc inner mx mx
  apply choosePair (v := v+1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
    (Nat.succ_lt_succ hc) (retained inner) (retained mx) (retained my)
  apply choosePair (a := 1) (b := 0) (v := c+2) (by omega) (by omega)
    (Nat.add_lt_add_right hd 2) (retained (retained outer))
    (retained (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact putBounded (x := x+3) (y := y+3) (d := d+3) (p := 0) (s := 2) (t := 1)
    (by omega) (by omega) (by omega)
    (retained (retained (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (retained (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (retained (retained (retained bad)))

end TimeTravelZF.Aux.Der
