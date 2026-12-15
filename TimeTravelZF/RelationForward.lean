import TimeTravelZF.RelationSyntax

/-! A selected code cannot give a spurious edge. The pair used to read
the entry and the pair used by the separating test have the SAME code,
so the coordinate derivation applies before transporting the pure test. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Relation
open F Der

variable {n m v d : Nat} {A : ZF.Formula} {Γ : Ctx}

private def transferMember {i j : Nat} (hi : i < n) (hj : j < n)
    (e : eq i j ∈ Γ) (pos : mem i v ∈ Γ) (bad : (mem j v).neg ∈ Γ) : Der n m Γ := by
  apply assertEq hj hi (symmEq hi (List.mem_cons_of_mem _ e) (List.mem_cons_self ..))
  exact eqMember (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
    (List.mem_cons_of_mem _ bad)

private def transferDomain (sc : A.Scoped (n+2))
    (x : mem 0 (v+6) ∈ Γ) (y : mem 1 (v+6) ∈ Γ) (test : atPair A 0 1 6 ∈ Γ)
    (exx : eq 0 3 ∈ Γ) (ey : eq 1 4 ∈ Γ) (bad : (domain A v 3 4 6).neg ∈ Γ) :
    Der (n+6) m Γ := by
  unfold domain at bad
  apply split bad
  · exact transferMember (by omega) (by omega) (List.mem_cons_of_mem _ exx)
      (List.mem_cons_of_mem _ x) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · exact transferMember (i := 1) (j := 4) (v := v+6) (by omega) (by omega)
      (by simp [ey]) (by simp [y]) (List.mem_cons_self ..)
  · exact Raw.transportTest (i := 0) (j := 1) (k := 3) (l := 4) A (· + 6) sc
      (by intro r hr; omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [exx]) (by simp [ey])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ test)) (List.mem_cons_self ..)

private def compareCodes (sc : A.Scoped (n+2)) (matchCode : criterion A v ∈ Γ)
    (orig : orderedAt 3 4 2 ∈ Γ) (bad : (domain A v 3 4 6).neg ∈ Γ) :
    Der (n+6) m Γ := by
  unfold criterion at matchCode
  apply unpack matchCode
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply coordinates (x := 0) (y := 1) (a := 3) (b := 4) (p := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (List.mem_cons_self ..)
    (by simp [orig])
  exact transferDomain (v := v) sc (by simp) (by simp) (by simp) (by simp)
    (List.mem_cons_self ..) (by simp [bad])

private def readSelected (sc : A.Scoped (n+2)) (sel : selectedAt A v ∈ Γ)
    (orig : orderedAt 1 2 0 ∈ Γ) (bad : (domain A v 1 2 4).neg ∈ Γ) :
    Der (n+4) m Γ := by
  unfold selectedAt at sel
  apply witness sel
  apply witness (List.mem_cons_self ..)
  have orig' : orderedAt 3 4 2 ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) orig)
  have deny : (domain A v 3 4 6).neg ∈ (Γ.map lift).map lift := by
    have h : (domain A v 1 2 4).lift.lift.neg ∈ (Γ.map lift).map lift :=
      List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) bad)
    rw [liftDomain, liftDomain] at h
    exact h
  exact compareCodes sc (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ orig'))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny))

def forward (sc : A.Scoped (n+2)) (law : (lawAt A v d).lift.lift ∈ Γ)
    (pos : entry 2 0 1 ∈ Γ) (bad : (domain A v 0 1 3).neg ∈ Γ) : Der (n+3) m Γ := by
  apply witness (A := conj (mem 0 3) (orderedAt 1 2 0)) pos
  apply unpack (List.mem_cons_self ..)
  have old := List.mem_map_of_mem (f := lift) law
  apply readCode (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)))
  apply useIff (A := mem 0 3) (B := conj (mem 0 (d+4)) (selectedAt A v))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_self ..)
  have deny : (domain A v 0 1 3).lift.neg ∈ Γ.map lift := List.mem_map_of_mem (f := lift) bad
  rw [liftDomain] at deny
  exact readSelected (v := v) sc (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by simp) (by simp [deny])

end TimeTravelZF.Aux.Relation
