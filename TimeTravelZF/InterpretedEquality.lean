import TimeTravelZF.JoinMatches

/-! From a ≡ b and c ≡ b derive a ≡ c by coding a relation on a
transitive envelope of a,c. Reflexivity then gives symmetry, and one
more application gives transitivity. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Der
open F TimeTravelZF.Aux.Relation

variable {n m a b c : Nat} {Γ : Ctx}

theorem fitSame (ha : a < n) (hb : b < n) : (sameAt a b).Fits n m :=
  embed_fits (ZF.ObjectTranslation.scoped_atom ZF.Bisimulation.same_scoped ha hb) m

def assertSame (ha : a < n) (hb : b < n) (proof : Der n m ((sameAt a b).neg :: Γ))
    (next : Der n m (sameAt a b :: Γ)) : Der n m Γ :=
  cut (fitSame ha hb) next proof

private def joinRoot (ha : a < n+4) (hb : b < n+4) (hc : c < n+4)
    (code : Join.law 0 ∈ Γ) (closed : closedUnderMembers 1 ∈ Γ)
    (first : bisimAt 3 ∈ Γ) (second : bisimAt 2 ∈ Γ)
    (x : mem a 1 ∈ Γ) (y : mem c 1 ∈ Γ)
    (l : entry 3 a b ∈ Γ) (r : entry 2 c b ∈ Γ)
    (bad : (sameAt a c).neg ∈ Γ) : Der (n+4) m Γ := by
  apply instanceAt (A := conj (bisimAt 0) (entry 0 (a+1) (c+1))) (Nat.succ_pos _) bad
  apply split (A := bisimAt 0) (B := entry 0 a c) (List.mem_cons_self ..)
  · exact Join.bisim (by simp [code]) (by simp [closed]) (by simp [first]) (by simp [second])
      (List.mem_cons_self ..)
  · exact Join.put (h := 0) ha hc hb (by simp [code]) (by simp [x]) (by simp [y])
      (by simp [l]) (by simp [r]) (List.mem_cons_self ..)

theorem liftSame (a b : Nat) : (sameAt a b).lift = sameAt (a+1) (b+1) := by
  unfold sameAt lift
  rw [embed_rename, ZF.ObjectTranslation.rename_atom ZF.Bisimulation.same_scoped]

theorem liftNotSame (a b : Nat) : (sameAt a b).neg.lift = (sameAt (a+1) (b+1)).neg :=
  congrArg F.neg (liftSame a b)

theorem moreSame {A B : F} (h : sameAt a b ∈ Γ) :
    sameAt (a+1) (b+1) ∈ A :: B :: Γ.map lift := by
  rw [← liftSame]
  exact upTwo h

theorem moreNotSame {A B : F} (h : (sameAt a b).neg ∈ Γ) :
    (sameAt (a+1) (b+1)).neg ∈ A :: B :: Γ.map lift := by
  rw [← liftNotSame]
  exact upTwo h

private theorem lawZero : condition Join.matrix 0 = Join.law 0 := rfl

private theorem bisimShift (f : Nat) : (bisimAt f).lift.lift = bisimAt (f+2) := rfl

private def localJoin (ha : a < n+2) (hb : b < n+2) (hc : c < n+2)
    (first : bisimAt 1 ∈ Γ) (second : bisimAt 0 ∈ Γ)
    (l : entry 1 a b ∈ Γ) (r : entry 0 c b ∈ Γ)
    (bad : (sameAt a c).neg ∈ Γ) : Der (n+2) m Γ := by
  apply withEnvelope ha hc
  have sc : Join.matrix.Scoped (n+3+2) :=
    ZF.Formula.scoped_mono (m := 5) (by decide) (by omega)
  apply withCode sc (Nat.succ_pos _)
  have old {X : F} (h : X ∈ Γ) : X.lift.lift ∈ condition Join.matrix 0 ::
      (mem (a+1) 0 :: mem (c+1) 0 :: closedUnderMembers 0 :: Γ.map lift).map lift :=
    List.mem_cons_of_mem _ (upMem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (upMem h)))))
  have left := old first
  have right := old second
  have deny := old bad
  rw [bisimShift] at left right
  rw [liftNotSame, liftNotSame] at deny
  exact joinRoot (a := a+2) (b := b+2) (c := c+2) (by omega) (by omega) (by omega)
    (List.mem_cons.mpr (Or.inl lawZero.symm))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))) left right
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (old l) (old r) deny

def sameJoin (ha : a < n) (hb : b < n) (hc : c < n)
    (l : sameAt a b ∈ Γ) (r : sameAt c b ∈ Γ)
    (bad : (sameAt a c).neg ∈ Γ) : Der n m Γ := by
  apply openSame l
  apply openSame (x := c+1) (y := b+1) (moreSame r)
  exact localJoin (a := a+2) (b := b+2) (c := c+2) (by omega) (by omega) (by omega)
    (upTwo (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (moreNotSame (moreNotSame bad))

def sameSymm (ha : a < n) (hb : b < n) (h : sameAt a b ∈ Γ)
    (bad : (sameAt b a).neg ∈ Γ) : Der n m Γ := by
  apply assertSame hb hb (sameRefl hb (List.mem_cons_self ..))
  exact sameJoin hb hb ha (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
    (List.mem_cons_of_mem _ bad)

def sameTrans (ha : a < n) (hb : b < n) (hc : c < n)
    (h : sameAt a b ∈ Γ) (k : sameAt b c ∈ Γ)
    (bad : (sameAt a c).neg ∈ Γ) : Der n m Γ := by
  apply assertSame hc hb (sameSymm hb hc (List.mem_cons_of_mem _ k) (List.mem_cons_self ..))
  exact sameJoin ha hb hc (List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ bad)

end TimeTravelZF.Aux.Der
