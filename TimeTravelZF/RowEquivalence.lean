import TimeTravelZF.RowRules

/-! If any index has inequivalent representatives, choose the least
such index. A challenge to agreement then yields a strictly smaller
failure. No object relation is defined using the mixed row predicate. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

variable {n m x y : Nat} {i : Num} {Γ : Ctx}

theorem liftEarlier : earlier.lift = earlier := by
  simp only [earlier, lift, rename, renameFailure]

theorem moreEarlier {A B : F} (h : earlier ∈ Γ) : earlier ∈ A :: B :: Γ.map lift :=
  liftEarlier ▸ upTwo h

theorem numberSame {A B : F} (h : sameAt x y ∈ Γ) :
    sameAt x y ∈ A :: B :: Γ.map liftN := by
  have e : (sameAt x y).liftN = sameAt x y := substEmbed _ _
  rw [← e]
  exact upN2 h

theorem numberDenied {A B : F} (h : (belongsAt x y).neg ∈ Γ) :
    (belongsAt x y).neg ∈ A :: B :: Γ.map liftN := by
  have e : (belongsAt x y).neg.liftN = (belongsAt x y).neg := congrArg F.neg (substEmbed _ _)
  rw [← e]
  exact upN2 h

def smaller (small : lt (.var 0) (.var 1) ∈ Γ) (min : earlier.liftN ∈ Γ)
    (next : Der n (m+2) ((failure (.var 0)).neg :: Γ)) : Der n (m+2) Γ := by
  unfold earlier liftN at min
  simp only [substN, substFailure] at min
  apply instanceN (t := .var 0) (by simp [width]) min
  simp only [instN, substN, substFailure]
  apply split (A := lt (.var 0) (.var 1)) (B := failure (.var 0)) (List.mem_cons_self ..)
  · exact clash (A := lt (.var 0) (.var 1)) (by simp [small]) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun q => List.mem_cons_of_mem _ q))

private def reply (hy : y < n+2) (target : row (.var 1) y ∈ Γ)
    (small : lt (.var 0) (.var 1) ∈ Γ) (low : row (.var 0) 0 ∈ Γ)
    (ok : (failure (.var 0)).neg ∈ Γ) (eq : sameAt 1 0 ∈ Γ)
    (bad : (belongsAt 1 y).neg ∈ Γ) : Der (n+2) (m+2) Γ := by
  apply withReply (x := y) (j := .var 0) (by omega) (by simp [width]) target small
  apply denyBelongs (i := 2) (j := y+1) (u := 0) (by omega) (moreDenied bad)
    (List.mem_cons_self ..)
  apply assertSame (a := 1) (b := 0) (by omega) (by omega)
  · have deny := upMem ok
    change (failure (.var 0)).lift.neg ∈ _ at deny
    unfold lift at deny
    rw [renameFailure] at deny
    exact ruleOut (i := .var 0) (x := 1) (y := 0) (by omega) (by omega)
      (tail (upTwo low)) (tail (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_self ..) (tail (tail deny))
  · exact sameTrans (a := 2) (b := 1) (c := 0) (by omega) (by omega) (by omega)
      (tail (moreSame eq)) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def transfer (hy : y < n+3) (src : row (.var 0) x ∈ Γ) (dst : row (.var 0) y ∈ Γ)
    (min : earlier ∈ Γ) (yes : belongsAt 0 x ∈ Γ) (bad : (belongsAt 0 y).neg ∈ Γ) :
    Der (n+3) (m+1) Γ := by
  apply openBelongs yes
  apply withLower (i := .var 0) (x := x+1) (y := 0) (by simp [width]) (by omega)
    (upTwo src) (List.mem_cons_self ..)
  apply smaller (List.mem_cons_self ..) (upN2 (moreEarlier min))
  exact reply (n := n+2) (y := y+1) (by omega)
    (List.mem_cons_of_mem _ (upN2 (upTwo dst))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (numberSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (List.mem_cons_of_mem _ (numberDenied (moreDenied bad)))

private def impossible (l : row (.var 0) 1 ∈ Γ) (r : row (.var 0) 0 ∈ Γ)
    (min : earlier ∈ Γ) (bad : (sameAt 1 0).neg ∈ Γ) : Der (n+2) (m+1) Γ := by
  have fit : (agree 1 0).Fits (n+2) (m+1) := by
    have left : (belongsAt 0 2).Fits (n+3) (m+1) := fitBelongs (by omega) (by omega)
    have right : (belongsAt 0 1).Fits (n+3) (m+1) := fitBelongs (by omega) (by omega)
    simp only [agree, all, F.iff, imp, Fits, num, obj, Nat.reduceAdd] at left right ⊢
    omega
  apply cut fit
  · exact sameOfAgree (i := 1) (j := 0) (by omega) (by omega)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ bad)
  apply denyAll (A := (belongsAt 0 2).iff (belongsAt 0 1)) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · apply denyImp (List.mem_cons_self ..)
    exact transfer (x := 2) (y := 1) (by omega)
      (tail (upTwo (List.mem_cons_of_mem _ l))) (tail (upTwo (List.mem_cons_of_mem _ r)))
      (tail (moreEarlier (List.mem_cons_of_mem _ min))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    exact transfer (x := 1) (y := 2) (by omega)
      (tail (upTwo (List.mem_cons_of_mem _ r))) (tail (upTwo (List.mem_cons_of_mem _ l)))
      (tail (moreEarlier (List.mem_cons_of_mem _ min))) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def noFailure (hi : width i ≤ m) (h : failure i ∈ Γ) : Der n m Γ := by
  have fit : (exN (conj (failure (.var 0)) earlier)).Fits n m := by
    have one : (failure (.var 0)).Fits n (m+1) := fitsFailure (by simp [width])
    unfold earlier
    simp only [Fits, obj, num, width] at one ⊢
    omega
  apply cut fit
  · apply openBothN (List.mem_cons_self ..)
    apply witness (A := ex (conj (row (.var 0) 1)
      (conj (row (.var 0) 0) (sameAt 1 0).neg))) (List.mem_cons_self ..)
    apply openBoth (List.mem_cons_self ..)
    apply unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have old : earlier ∈ (failure (.var 0) :: earlier :: (exN (conj (failure (.var 0)) earlier) :: Γ).map liftN).map lift := by
      rw [← liftEarlier]
      exact upMem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact impossible (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
      (tail (moreEarlier (List.mem_cons_of_mem _ old)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply least (P := failure (.var 0)) (fitsFailure (by simp [width])) hi
    · rw [instN, substFailure]
      exact List.mem_cons_of_mem _ h
    · unfold leastNumber
      rw [substFailure]
      exact List.mem_cons_self ..

def equivalent (hi : width i ≤ m) (hx : x < n) (hy : y < n)
    (a : row i x ∈ Γ) (b : row i y ∈ Γ) (bad : (sameAt x y).neg ∈ Γ) : Der n m Γ := by
  apply cut (fitsFailure hi)
  · exact noFailure hi (List.mem_cons_self ..)
  · exact ruleOut hx hy (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b)
      (List.mem_cons_of_mem _ bad) (List.mem_cons_self ..)

end TimeTravelZF.Aux.Rows
