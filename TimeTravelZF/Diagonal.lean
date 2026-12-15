import TimeTravelZF.RelationCoding
import TimeTravelZF.Bisimulation

/-! A code for raw identity on a transitive envelope witnesses the
reflexivity of the interpreted equality. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F Der TimeTravelZF.Aux.Relation

def sameAt (i j : Nat) :=
  embed (ZF.ObjectTranslation.atom ZF.Bisimulation.same i j)

def bisimAt (f : Nat) := embed (ZF.Bisimulation.bisim f)

def diagonal (f v : Nat) :=
  all (all ((entry (f+2) 0 1).iff
    (conj (mem 0 (v+2)) (conj (mem 1 (v+2)) (eq 0 1)))))

namespace Der
variable {n m i j u f v : Nat} {Γ : Ctx}

def withEnvelope (hi : i < n) (hj : j < n)
    (next : Der (n+1) m (mem (i+1) 0 :: mem (j+1) 0 :: closedUnderMembers 0 :: Γ.map lift)) :
    Der n m Γ := by
  have fit : (envelope i j).Fits n m := by
    simp only [envelope, closedUnderMembers, all, imp, Fits, num, obj]; omega
  refine cut fit ?_ (getEnvelope hi hj (List.mem_cons_self ..))
  apply witness (A := conj (mem (i+1) 0) (conj (mem (j+1) 0) (closedUnderMembers 0)))
    (List.mem_cons_self ..)
  apply unpack (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X h
  simp only [List.mem_cons, List.map_cons] at h ⊢
  rcases h with rfl | rfl | rfl | h <;> simp_all

private theorem fitEntry (hf : f < n) (hi : i < n) (hj : j < n) :
    (entry f i j).Fits n m := by
  simp only [entry, ZF.Omega.entry, ZF.Omega.ordered, ZF.Omega.pair, ZF.Formula.all,
    ZF.Formula.iff, ZF.Formula.imp, ZF.Formula.disj, embed, Fits, obj, num]
  omega

theorem fitCode {A : ZF.Formula} (sc : A.Scoped (n+2)) (hv : v < n) :
    (codeExists A v).Fits n m := by
  have hs : (A.rename (args 0 1 3)).Scoped (n+3) := by
    apply ZF.Formula.scoped_rename sc
    intro k hk
    match k with
    | 0 => exact Nat.succ_pos _
    | 1 => change 1 < _; omega
    | k+2 => change k+3 < _; omega
  have h := embed_fits hs m
  have he : (entry 2 0 1).Fits (n+3) m := fitEntry (by omega) (by omega) (by omega)
  simp only [codeExists, condition, domain, atPair, all, F.iff, imp, Fits, num, obj] at h he ⊢
  omega

def withCode {A : ZF.Formula} (sc : A.Scoped (n+2)) (hv : v < n)
    (next : Der (n+1) m (condition A v :: Γ.map lift)) : Der n m Γ := by
  refine cut (fitCode sc hv) ?_ (Relation.encode sc hv (List.mem_cons_self ..))
  apply witness (A := condition A v) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def inside (hi : i < n) (hu : u < n) (closed : closedUnderMembers v ∈ Γ)
    (outer : mem i v ∈ Γ) (inner : mem u i ∈ Γ) (bad : (mem u v).neg ∈ Γ) : Der n m Γ := by
  unfold closedUnderMembers at closed
  apply useAll hi closed
  apply useAll (A := imp (conj (mem (i+1) (v+1)) (mem 0 (i+1))) (mem 0 (v+1))) hu
    (List.mem_cons_self ..)
  apply split (A := conj (mem i v) (mem u i)) (B := (mem u v).neg) (List.mem_cons_self ..)
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem i v) (by simp [outer]) (List.mem_cons_self ..)
    · exact clash (A := mem u i) (by simp [inner]) (List.mem_cons_self ..)
  · exact clash (A := (mem u v).neg) (by simp [bad]) (List.mem_cons_self ..)

def readDiagonal (hi : i < n) (hj : j < n) (law : diagonal f v ∈ Γ)
    (next : Der n m ((entry f i j).iff (conj (mem i v) (conj (mem j v) (eq i j))) :: Γ)) :
    Der n m Γ := by
  unfold diagonal at law
  apply useAll hj law
  apply useAll (A := (entry (f+1) 0 (j+1)).iff
    (conj (mem 0 (v+1)) (conj (mem (j+1) (v+1)) (eq 0 (j+1))))) hi (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

def diagonalEntry (hi : i < n) (law : diagonal f v ∈ Γ)
    (h : mem i v ∈ Γ) (bad : (entry f i i).neg ∈ Γ) : Der n m Γ := by
  apply readDiagonal hi hi law
  apply unpack (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem i v) (by simp [h]) (List.mem_cons_self ..)
    apply split (List.mem_cons_self ..)
    · exact clash (A := mem i v) (by simp [h]) (List.mem_cons_self ..)
    · exact refl (List.mem_cons_self ..)
  · exact clash (A := (entry f i i).neg) (by simp [bad]) (List.mem_cons_self ..)

private def diagonalReply (hi : i < n) (hu : u < n) (hv : v < n)
    (law : diagonal f v ∈ Γ) (closed : closedUnderMembers v ∈ Γ)
    (outer : mem i v ∈ Γ) (inner : mem u i ∈ Γ) (bad : (entry f u u).neg ∈ Γ) :
    Der n m Γ := by
  apply assertMem hu hv
  · exact inside hi hu (List.mem_cons_of_mem _ closed) (List.mem_cons_of_mem _ outer)
      (List.mem_cons_of_mem _ inner) (List.mem_cons_self ..)
  exact diagonalEntry hu (List.mem_cons_of_mem _ law) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ bad)

private def diagonalForth (law : diagonal 2 3 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (h : mem 1 3 ∈ Γ) (e : eq 1 0 ∈ Γ)
    (bad : (embed (ZF.Bisimulation.forth 2 1 0)).neg ∈ Γ) : Der (n+4) m Γ := by
  have law' : diagonal 3 4 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) law
  have cl : closedUnderMembers 4 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) closed
  have mem' : mem 2 4 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) h
  have e' : eq 2 1 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) e
  apply denyAll (A := imp (mem 0 2) (ex (conj (mem 0 2) (entry 4 1 0)))) bad
  apply denyImp (List.mem_cons_self ..)
  apply instanceAt (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (A := mem 0 1) (B := entry 3 0 0) (List.mem_cons_self ..)
  · apply assertEq (i := 1) (j := 2) (by omega) (by omega)
      (symmEq (i := 2) (j := 1) (by omega) (by simp [e']) (List.mem_cons_self ..))
    exact eqContainer (a := 0) (List.mem_cons_self ..) (by simp) (by simp)
  · exact diagonalReply (i := 2) (u := 0) (v := 4) (f := 3) (by omega) (by omega)
      (by omega) (by simp [law']) (by simp [cl]) (by simp [mem']) (by simp)
      (List.mem_cons_self ..)

private def diagonalBack (law : diagonal 2 3 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (h : mem 0 3 ∈ Γ) (e : eq 1 0 ∈ Γ)
    (bad : (embed (ZF.Bisimulation.back 2 1 0)).neg ∈ Γ) : Der (n+4) m Γ := by
  have law' : diagonal 3 4 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) law
  have cl : closedUnderMembers 4 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) closed
  have mem' : mem 1 4 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) h
  have e' : eq 2 1 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) e
  apply denyAll (A := imp (mem 0 1) (ex (conj (mem 0 3) (entry 4 0 1)))) bad
  apply denyImp (List.mem_cons_self ..)
  apply instanceAt (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (A := mem 0 2) (B := entry 3 0 0) (List.mem_cons_self ..)
  · exact eqContainer (i := 2) (j := 1) (a := 0) (by simp [e']) (by simp) (List.mem_cons_self ..)
  · exact diagonalReply (i := 1) (u := 0) (v := 4) (f := 3) (by omega) (by omega)
      (by omega) (by simp [law']) (by simp [cl]) (by simp [mem']) (by simp)
      (List.mem_cons_self ..)

private def diagonalStep (law : diagonal 2 3 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (pos : entry 2 1 0 ∈ Γ)
    (bad : (conj (embed (ZF.Bisimulation.forth 2 1 0))
      (embed (ZF.Bisimulation.back 2 1 0))).neg ∈ Γ) : Der (n+4) m Γ := by
  apply readDiagonal (i := 1) (j := 0) (by omega) (by omega) law
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  apply unpack (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ bad))))))
  · exact diagonalForth (by simp [law]) (by simp [closed]) (by simp) (by simp)
      (List.mem_cons_self ..)
  · exact diagonalBack (by simp [law]) (by simp [closed]) (by simp) (by simp)
      (List.mem_cons_self ..)

def diagonalBisim (law : diagonal 0 1 ∈ Γ) (closed : closedUnderMembers 1 ∈ Γ)
    (bad : (bisimAt 0).neg ∈ Γ) : Der (n+2) m Γ := by
  let A := imp (entry 2 1 0) (conj (embed (ZF.Bisimulation.forth 2 1 0))
    (embed (ZF.Bisimulation.back 2 1 0)))
  apply denyAll (A := all A) bad
  apply denyAll (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_self ..)
  have h : diagonal 2 3 ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) law)
  have c : closedUnderMembers 3 ∈ (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) closed)
  exact diagonalStep (by simp only [List.mem_cons, List.map_cons, h, or_true])
    (by simp only [List.mem_cons, List.map_cons, c, or_true]) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- A derivation of interpreted reflexivity, with no hypothesis that a
bisimulation code is already supplied. -/
def sameRefl (hi : i < n) (bad : (sameAt i i).neg ∈ Γ) : Der n m Γ := by
  apply withEnvelope hi hi
  have sc : (ZF.Formula.eq 0 1).Scoped (n+1+2) := by simp
  apply withCode sc (Nat.succ_pos n)
  have deny : (ex (conj (bisimAt 0) (entry 0 (i+3) (i+3)))).neg ∈
      (Γ.map lift).map lift :=
    List.mem_map_of_mem (f := lift) (List.mem_map_of_mem (f := lift) bad)
  apply instanceAt (Nat.succ_pos _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny))))
  apply split (A := bisimAt 0) (B := entry 0 (i+2) (i+2)) (List.mem_cons_self ..)
  · exact diagonalBisim (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) (List.mem_cons_self ..)
  · exact diagonalEntry (i := i+2) (f := 0) (v := 1) (by omega)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..)))) (List.mem_cons_self ..)

end Der
end TimeTravelZF.Aux
