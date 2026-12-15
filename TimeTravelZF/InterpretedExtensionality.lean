import TimeTravelZF.Agreement

/-! For a raw challenge u ∈ x, agreement gives interpreted membership
of u in y. Opening this membership yields a raw reply v ∈ y and
interpreted equality of u and v. The equality gives agreement again. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Agreement
open F Der TimeTravelZF.Aux.Relation

variable {n m i j u : Nat} {Γ : Ctx}

private theorem tail {A B C : F} (a : A ∈ Γ) : A ∈ B :: C :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a)

private theorem raiseLaw {f : Nat} {A B : F} (a : law f ∈ Γ) :
    law (f+1) ∈ A :: B :: Γ.map lift := by
  rw [← liftLaw]
  exact upTwo a

private theorem raiseAgree {A B : F} (a : agree i j ∈ Γ) :
    agree (i+1) (j+1) ∈ A :: B :: Γ.map lift := by
  rw [← show (agree i j).lift = agree (i+1) (j+1) from renameAgree Nat.succ i j]
  exact upTwo a

private def transfer (hi : i < n) (hu : u < n) (raw : mem u i ∈ Γ)
    (p : agree i j ∈ Γ ∨ agree j i ∈ Γ)
    (next : Der (n+1) m (mem 0 (j+1) :: sameAt (u+1) 0 :: Γ.map lift)) : Der n m Γ := by
  refine cut (fitBelongs hu hi) ?_ (rawBelongs hu (List.mem_cons_of_mem _ raw) (List.mem_cons_self ..))
  have done : Der n m (belongsAt u j :: belongsAt u i :: Γ) := by
    apply openBelongs (i := u) (j := j) (List.mem_cons_self ..)
    refine keep ?_ next
    intro X hx
    simp only [List.map_cons, List.mem_cons] at hx ⊢
    exact hx.imp_right (fun q => q.imp_right (fun w => Or.inr (Or.inr w)))
  by_cases d : agree i j ∈ Γ
  · apply specialize hu (List.mem_cons_of_mem _ d)
    apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine keep ?_ done
    intro X hx
    simp only [List.mem_cons] at hx ⊢
    exact hx.imp_right Or.inr
  · apply specialize hu (List.mem_cons_of_mem _ (p.resolve_left d))
    apply useReverse (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine keep ?_ done
    intro X hx
    simp only [List.mem_cons] at hx ⊢
    exact hx.imp_right Or.inr

private def finish (hi : i < n+6) (hj : j < n+6)
    (code : law 4 ∈ Γ) (closed : closedUnderMembers 5 ∈ Γ)
    (x : mem 3 5 ∈ Γ) (y : mem 2 5 ∈ Γ) (l : mem i 3 ∈ Γ) (r : mem j 2 ∈ Γ)
    (eq : sameAt i j ∈ Γ) (bad : (entry 4 i j).neg ∈ Γ) : Der (n+6) m Γ := by
  apply assertMem hi (show 5 < n+6 by omega)
  · exact inside (by omega : 3 < n+6) hi (List.mem_cons_of_mem _ closed)
      (List.mem_cons_of_mem _ x) (List.mem_cons_of_mem _ l) (List.mem_cons_self ..)
  apply assertMem hj (show 5 < n+6 by omega)
  · exact inside (by omega : 2 < n+6) hj (tail closed) (tail y) (tail r) (List.mem_cons_self ..)
  exact put (h := 4) hi hj (tail code) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_self ..) (ofSame hi hj (List.mem_cons_of_mem _ (tail eq))
      (List.mem_cons_self ..)) (tail bad)

def forth (code : law 2 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (x : mem 1 3 ∈ Γ) (y : mem 0 3 ∈ Γ) (p : agree 1 0 ∈ Γ)
    (bad : (leftMatch 2 1 0).neg ∈ Γ) : Der (n+4) m Γ := by
  apply challenge (A := mem 0 2) (B := ex (conj (mem 0 2) (entry 4 1 0))) bad
  apply transfer (i := 2) (j := 1) (u := 0) (by omega) (by omega)
    (List.mem_cons_self ..) (Or.inl (raiseAgree p))
  apply instanceAt (A := conj (mem 0 3) (entry 5 2 0)) (Nat.succ_pos _)
    (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  apply split (A := mem 0 2) (B := entry 4 1 0) (List.mem_cons_self ..)
  · exact clash (A := mem 0 2) (by simp) (List.mem_cons_self ..)
  exact finish (i := 1) (j := 0) (by omega) (by omega)
    (tail (raiseLaw (raiseLaw code))) (tail (upTwo (upTwo closed)))
    (tail (upTwo (upTwo x))) (tail (upTwo (upTwo y)))
    (tail (upTwo (List.mem_cons_self ..))) (tail (List.mem_cons_self ..))
    (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)

def back (code : law 2 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (x : mem 1 3 ∈ Γ) (y : mem 0 3 ∈ Γ) (p : agree 1 0 ∈ Γ)
    (bad : (rightMatch 2 1 0).neg ∈ Γ) : Der (n+4) m Γ := by
  apply challenge (A := mem 0 1) (B := ex (conj (mem 0 3) (entry 4 0 1))) bad
  apply transfer (i := 1) (j := 2) (u := 0) (by omega) (by omega)
    (List.mem_cons_self ..) (Or.inr (raiseAgree p))
  apply instanceAt (A := conj (mem 0 4) (entry 5 0 2)) (Nat.succ_pos _)
    (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  apply split (A := mem 0 3) (B := entry 4 0 1) (List.mem_cons_self ..)
  · exact clash (A := mem 0 3) (by simp) (List.mem_cons_self ..)
  apply assertSame (a := 0) (b := 1) (by omega) (by omega)
  · exact sameSymm (a := 1) (b := 0) (by omega) (by omega)
      (tail (tail (List.mem_cons_self ..))) (List.mem_cons_self ..)
  exact finish (i := 0) (j := 1) (by omega) (by omega)
    (List.mem_cons_of_mem _ (tail (raiseLaw (raiseLaw code))))
    (List.mem_cons_of_mem _ (tail (upTwo (upTwo closed))))
    (List.mem_cons_of_mem _ (tail (upTwo (upTwo x))))
    (List.mem_cons_of_mem _ (tail (upTwo (upTwo y))))
    (List.mem_cons_of_mem _ (tail (List.mem_cons_self ..)))
    (List.mem_cons_of_mem _ (tail (upTwo (List.mem_cons_self ..))))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

private def checkPair (code : law 2 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (pos : entry 2 1 0 ∈ Γ) (bad : (replies 2 1 0).neg ∈ Γ) : Der (n+4) m Γ := by
  apply read (h := 2) (i := 1) (j := 0) (by omega) (by omega) code
  apply useIff (List.mem_cons_self ..) (List.mem_cons_of_mem _ pos)
  apply unpack (A := mem 1 3) (B := conj (mem 0 3) (agree 1 0)) (List.mem_cons_self ..)
  apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply split (A := leftMatch 2 1 0) (B := rightMatch 2 1 0) (tail (tail (tail bad)))
  · exact forth (by simp [code]) (by simp [closed]) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_self ..))
      (List.mem_cons_self ..)
  · exact back (by simp [code]) (by simp [closed]) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_self ..))
      (List.mem_cons_self ..)

def bisim (code : law 0 ∈ Γ) (closed : closedUnderMembers 1 ∈ Γ)
    (bad : (bisimAt 0).neg ∈ Γ) : Der (n+2) m Γ := by
  let A := imp (entry 2 1 0) (replies 2 1 0)
  apply denyAll (A := all A) bad
  apply challenge (A := entry 2 1 0) (B := replies 2 1 0) (List.mem_cons_self ..)
  have old {X : F} (hx : X ∈ Γ) :
      X.lift.lift ∈ entry 2 1 0 :: (replies 2 1 0).neg :: (A.all.neg :: Γ.map lift).map lift :=
    upTwo (List.mem_cons_of_mem _ (upMem hx))
  have law2 := old code
  rw [liftLaw, liftLaw] at law2
  exact checkPair law2 (old closed) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def sameOfAgree (hi : i < n) (hj : j < n) (p : agree i j ∈ Γ)
    (bad : (sameAt i j).neg ∈ Γ) : Der n m Γ := by
  apply withEnvelope hi hj
  apply withCode matrixScoped (Nat.succ_pos n)
  rw [codeZero]
  simp only [List.map_cons]
  have deny := upMem (upMem bad)
  rw [liftNotSame, liftNotSame] at deny
  have pos := upMem (upMem p)
  unfold lift at pos
  rw [renameAgree, renameAgree] at pos
  apply instanceAt (A := conj (bisimAt 0) (entry 0 (i+3) (j+3))) (Nat.succ_pos _)
    (tail (tail deny))
  apply split (A := bisimAt 0) (B := entry 0 (i+2) (j+2)) (List.mem_cons_self ..)
  · exact bisim (tail (List.mem_cons_self ..))
      (tail (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)
  · refine put (i := i+2) (j := j+2) (h := 0) (by omega) (by omega)
      (tail (List.mem_cons_self ..)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (tail (tail (List.mem_cons_self ..))) ?_ (List.mem_cons_self ..)
    exact clash (A := agree (i+2) (j+2))
      (tail (tail (tail (List.mem_cons_of_mem _ pos)))) (List.mem_cons_self ..)

def extensionality (bad : (embed (ZF.Bisimulation.templates.translate ZF.extensionality)).neg ∈ Γ) :
    Der n m Γ := by
  apply denyAll (A := all ((agree 1 0).imp (sameAt 1 0))) bad
  apply denyAll (List.mem_cons_self ..)
  apply denyImp (List.mem_cons_self ..)
  exact sameOfAgree (i := 1) (j := 0) (by omega) (by omega)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end TimeTravelZF.Aux.Agreement
