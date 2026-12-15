import TimeTravelZF.InterpretedExtensionality

/-! Empty Set and Pairing. Raw equality transports the right coordinate
of the bisimulation formula. The converse implication is never needed. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Interpreted
open F Der ZF.Bisimulation

variable {n m i j u a b s : Nat} {Γ : Ctx}

private theorem tail {A B C : F} (a : A ∈ Γ) : A ∈ B :: C :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a)

def replaceRight (hu : u < n) (hi : i < n) (hj : j < n)
    (raw : eq i j ∈ Γ) (yes : sameAt u i ∈ Γ) (no : (sameAt u j).neg ∈ Γ) : Der n m Γ := by
  apply assertEq hu hu (refl (List.mem_cons_self ..))
  exact Raw.transportTest (q := 0) same id same_scoped (by intros; omega)
    hu hi hu hj (List.mem_cons_self ..) (List.mem_cons_of_mem _ raw)
    (List.mem_cons_of_mem _ yes) (List.mem_cons_of_mem _ no)

private def noneSpec := (ex (all (belongsAt 0 1).neg)).neg

private theorem shiftNone : noneSpec.lift = noneSpec := by
  simp only [noneSpec, lift, all, rename, Agreement.renameBelongs]
  rfl

private theorem instNone : (all (belongsAt 0 1).neg).inst 0 = all (belongsAt 0 1).neg := by
  simp only [inst, all, rename, Agreement.renameBelongs]
  rfl

def empty (bad : (embed (templates.translate ZF.empty)).neg ∈ Γ) : Der n m Γ := by
  change noneSpec ∈ Γ at bad
  apply fresh
  let B := (ZF.Formula.eq 0 0).neg
  have fit : (separation 0 B).Fits (n+1) m := by
    simp only [separation, test, exactMembers, all, F.iff, imp, B, Fits, obj, num,
      embed, rename, ZF.up_zero, ZF.up_succ]
    omega
  refine cut fit ?_ (separate (Nat.succ_pos _) (by simp [B]) (List.mem_cons_self ..))
  apply witness (A := exactMembers (test 0 B)) (List.mem_cons_self ..)
  have denied := upMem (upMem bad)
  rw [shiftNone, shiftNone] at denied
  simp only [List.map_cons]
  apply instanceAt (A := all (belongsAt 0 1).neg) (Nat.succ_pos _) (tail denied)
  rw [instNone]
  apply denyAll (A := (belongsAt 0 1).neg) (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  apply openBelongs (i := 0) (j := 1) (List.mem_cons_self ..)
  apply useAll (A := (mem 0 3).iff (conj (mem 0 4) (eq 0 0).neg)) (Nat.succ_pos _)
    (upTwo (tail (upMem (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  apply useIff (A := mem 0 2) (B := conj (mem 0 3) (eq 0 0).neg)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (List.mem_cons_self ..)
  exact refl (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def eitherSame (u a b : Nat) := (conj (sameAt u a).neg (sameAt u b).neg).neg

private def forward (ha : a < n) (hb : b < n) (hu : u < n)
    (pair : pairAt a b s ∈ Γ) (yes : belongsAt u s ∈ Γ)
    (no : (eitherSame u a b).neg ∈ Γ) : Der n m Γ := by
  apply doubleNeg no
  apply unpack (List.mem_cons_self ..)
  apply openBelongs (i := u) (j := s) (List.mem_cons_of_mem _ (tail yes))
  apply pairCases (a := a+1) (b := b+1) (s := s+1) (u := 0) (Nat.succ_pos _)
    (upTwo (List.mem_cons_of_mem _ (tail pair))) (List.mem_cons_self ..)
  · exact replaceRight (u := u+1) (i := 0) (j := a+1) (by omega) (by omega) (by omega)
      (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (moreNotSame (List.mem_cons_self ..)))
  · exact replaceRight (u := u+1) (i := 0) (j := b+1) (by omega) (by omega) (by omega)
      (List.mem_cons_self ..) (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (moreNotSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

private def putSide (hi : i < n) (hs : s < n) (side : i = a ∨ i = b)
    (pair : pairAt a b s ∈ Γ) (yes : sameAt u i ∈ Γ)
    (no : (belongsAt u s).neg ∈ Γ) : Der n m Γ := by
  apply assertMem hi hs
  · exact pairPut hi (List.mem_cons_of_mem _ pair) side (List.mem_cons_self ..)
  apply denyBelongs hi (List.mem_cons_of_mem _ no) (List.mem_cons_self ..)
  exact clash (tail yes) (List.mem_cons_self ..)

private def characterize (ha : a < n) (hb : b < n) (hs : s < n) (hu : u < n)
    (pair : pairAt a b s ∈ Γ)
    (bad : ((belongsAt u s).iff (eitherSame u a b)).neg ∈ Γ) : Der n m Γ := by
  apply split bad
  · apply denyImp (List.mem_cons_self ..)
    exact forward ha hb hu (List.mem_cons_of_mem _ (tail pair))
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    apply casesOr (A := sameAt u a) (B := sameAt u b) (List.mem_cons_self ..)
    · exact putSide ha hs (Or.inl rfl) (tail (tail pair)) (List.mem_cons_self ..)
        (tail (List.mem_cons_self ..))
    · exact putSide hb hs (Or.inr rfl) (tail (tail pair)) (List.mem_cons_self ..)
        (tail (List.mem_cons_self ..))

private def pairSpec (a b : Nat) := all ((belongsAt 0 1).iff (eitherSame 0 (a+2) (b+2)))

private theorem renameSame (σ : Nat → Nat) (x y : Nat) :
    (sameAt x y).rename σ = sameAt (σ x) (σ y) := by
  unfold sameAt
  rw [embed_rename, ZF.ObjectTranslation.rename_atom same_scoped]

private theorem shiftPair : (ex (pairSpec 1 0)).neg.lift = (ex (pairSpec 2 1)).neg := by
  simp only [pairSpec, eitherSame, lift, all, F.iff, imp, rename, Agreement.renameBelongs, renameSame]
  rfl

private theorem instPair : (pairSpec 2 1).inst 0 =
    all ((belongsAt 0 1).iff (eitherSame 0 3 2)) := by
  simp only [pairSpec, eitherSame, inst, all, F.iff, imp, rename, Agreement.renameBelongs, renameSame]
  rfl

def pairing (bad : (embed (templates.translate ZF.pairing)).neg ∈ Γ) : Der n m Γ := by
  apply denyAll (A := all (ex (pairSpec 1 0))) bad
  apply denyAll (List.mem_cons_self ..)
  have fit : (rawPair 1 0).Fits (n+2) m := by
    simp only [rawPair, ZF.Omega.pair, ZF.Formula.all, ZF.Formula.iff, ZF.Formula.imp,
      ZF.Formula.disj, embed, Fits, obj, num]
    omega
  refine cut fit ?_ (Der.pairing (by omega) (by omega) (List.mem_cons_self ..))
  apply witness (A := pairAt 2 1 0) (List.mem_cons_self ..)
  simp only [List.map_cons, shiftPair]
  apply instanceAt (A := pairSpec 2 1) (Nat.succ_pos _) (tail (List.mem_cons_self ..))
  rw [instPair]
  apply denyAll (A := (belongsAt 0 1).iff (eitherSame 0 3 2)) (List.mem_cons_self ..)
  exact characterize (a := 3) (b := 2) (s := 1) (u := 0) (by omega) (by omega)
    (by omega) (by omega) (List.mem_cons_of_mem _ (upMem (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Interpreted
