import TimeTravelZF.RelationForward

/-! Conversely the two covers supply a bounded representative of the
requested pair. The selecting formula can use the original coordinates. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Relation
open F Der

variable {n m v c d : Nat} {A : ZF.Formula} {Γ : Ctx}

private def putSelected (x : mem 1 (v+4) ∈ Γ) (y : mem 2 (v+4) ∈ Γ)
    (ord : orderedAt 1 2 0 ∈ Γ) (test : atPair A 1 2 4 ∈ Γ)
    (bad : (selectedAt A v).neg ∈ Γ) : Der (n+4) m Γ := by
  unfold selectedAt at bad
  apply instanceAt (i := 2) (by omega) bad
  apply instanceAt (A := (criterion A v).rename (ZF.up (ZF.push 2 id)))
    (i := 1) (by omega) (List.mem_cons_self ..)
  rw [criterionInst]
  apply split (List.mem_cons_self ..)
  · exact clash (A := mem 1 (v+4)) (by simp [x]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := mem 2 (v+4)) (by simp [y]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact clash (A := orderedAt 1 2 0) (by simp [ord]) (List.mem_cons_self ..)
  · exact clash (A := atPair A 1 2 4) (by simp [test]) (List.mem_cons_self ..)

private def includeCode (x : mem 1 (v+4) ∈ Γ) (y : mem 2 (v+4) ∈ Γ)
    (ord : orderedAt 1 2 0 ∈ Γ) (test : atPair A 1 2 4 ∈ Γ)
    (member : mem 0 (d+4) ∈ Γ) (law : (lawAt A v d).lift.lift.lift ∈ Γ)
    (bad : (mem 0 3).neg ∈ Γ) : Der (n+4) m Γ := by
  apply readCode law
  apply unpack (A := imp (mem 0 3) (conj (mem 0 (d+4)) (selectedAt A v)))
    (B := imp (conj (mem 0 (d+4)) (selectedAt A v)) (mem 0 3)) (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem 0 (d+4)) (by simp [member]) (List.mem_cons_self ..)
    · exact putSelected (v := v) (A := A) (by simp [x]) (by simp [y]) (by simp [ord])
        (by simp [test]) (List.mem_cons_self ..)
  · exact clash (A := (mem 0 3).neg) (by simp [bad]) (List.mem_cons_self ..)

private def fromBounded (law : (lawAt A v d).lift.lift ∈ Γ)
    (x : mem 0 (v+3) ∈ Γ) (y : mem 1 (v+3) ∈ Γ) (test : atPair A 0 1 3 ∈ Γ)
    (existsCode : boundedOrdered 0 1 (d+3) ∈ Γ) (bad : (entry 2 0 1).neg ∈ Γ) :
    Der (n+3) m Γ := by
  unfold boundedOrdered at existsCode
  apply witness existsCode
  apply unpack (List.mem_cons_self ..)
  let B := conj (mem 0 3) (orderedAt 1 2 0)
  have deny : (ex (B.rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ deny)))
  rw [cancel]
  apply split (A := mem 0 3) (B := orderedAt 1 2 0) (List.mem_cons_self ..)
  · have old {U : F} (h : U ∈ Γ) : U.lift ∈ Γ.map lift := List.mem_map_of_mem h
    have x' : mem 1 (v+4) ∈ Γ.map lift := old x
    have y' : mem 2 (v+4) ∈ Γ.map lift := old y
    have tst := old test
    rw [liftAt] at tst
    exact includeCode (v := v) (d := d) (A := A)
      (by simp [x']) (by simp [y']) (by simp) (by simp [tst]) (by simp)
      (by simp [old law]) (List.mem_cons_self ..)
  · exact clash (A := orderedAt 1 2 0) (by simp) (List.mem_cons_self ..)

def backward (hc : c < n) (hd : d < n)
    (inner : covers (c+3) (v+3) ∈ Γ) (outer : covers (d+3) (c+3) ∈ Γ)
    (law : (lawAt A v d).lift.lift ∈ Γ)
    (pos : domain A v 0 1 3 ∈ Γ) (bad : (entry 2 0 1).neg ∈ Γ) : Der (n+3) m Γ := by
  have fit : (boundedOrdered 0 1 (d+3)).Fits (n+3) m := by
    simp only [boundedOrdered, orderedAt, ZF.Omega.ordered, ZF.Omega.pair, ZF.Formula.all,
      ZF.Formula.iff, ZF.Formula.imp, ZF.Formula.disj, embed, Fits, obj, num]
    omega
  unfold domain at pos
  apply unpack pos
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply cut fit
  · exact fromBounded (v := v) (d := d) (A := A) (by simp [law]) (by simp)
      (by simp) (by simp) (List.mem_cons_self ..) (by simp [bad])
  · exact getBoundedOrdered (x := 0) (y := 1) (c := c+3) (d := d+3) (v := v+3)
      (by omega) (by omega) (by omega) (by omega) (by simp [inner]) (by simp [outer])
      (by simp) (by simp) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Relation
