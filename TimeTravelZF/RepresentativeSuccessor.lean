import TimeTravelZF.OmegaCoverage

/-! Changing the output representative preserves the successor predicate.
The predecessor stays fixed throughout both membership tests. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Rows
open F Der Agreement
open TimeTravelZF.Aux.Union (tail)

variable {n m x y b : Nat} {Γ : Ctx} {i : Num}

theorem fitsVacant (hx : x < n) : (vacant x).Fits n m :=
  embed_fits (ZF.Bisimulation.templates.preservesScope (ZF.Omega.scoped_zero hx)) m

theorem fitsSucc (hy : y < n) (hx : x < n) : (successor y x).Fits n m :=
  embed_fits (ZF.Bisimulation.templates.preservesScope (ZF.Omega.scoped_successor hx hy)) m

theorem liftRep (i : Num) (x : Nat) :
    (represents i x).lift = represents i (x+1) := renameRep _ _ _

theorem shiftDeny {A B : F} (e : A.lift = B) (h : A.neg ∈ Γ) :
    B.neg ∈ Γ.map lift := by
  rw [← e]
  exact upMem h

def fromZero (hx : x < n) (h : represents .zero x ∈ Γ) (bad : (vacant x).neg ∈ Γ) :
    Der n m Γ := by
  apply useRep h
  apply cut (fitsVacant (x := 0) (by omega))
  · have deny := shiftDeny (liftVacant x) bad
    unfold vacant at deny
    apply denyAll (List.mem_cons_of_mem _ (tail deny))
    apply doubleNeg (List.mem_cons_self ..)
    apply assertBelongs (i := 0) (j := 1) (by omega) (by omega)
    · exact transportRight (i := 0) (j := x+2) (l := 1) (by omega) (by omega) (by omega)
        (List.mem_cons_of_mem _ (moreSame (tail (List.mem_cons_self ..))))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    exact exclude (u := 0) (x := 1) (by omega)
      (List.mem_cons_of_mem _ (by rw [← liftVacant]; exact upTwo (List.mem_cons_self ..)))
      (List.mem_cons_self ..)
  exact rowZero (x := 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def toZero (hx : x < n) (h : vacant x ∈ Γ) (bad : (represents .zero x).neg ∈ Γ) :
    Der n m Γ := by
  apply chooseRow (i := .zero) (Nat.zero_le _)
  apply cut (fitsVacant (x := 0) (by omega))
  · apply assertSame (a := x+1) (b := 0) (by omega) (by omega)
    · exact emptyUnique (x := x+1) (y := 0) (by omega) (by omega)
        (List.mem_cons_of_mem _ (by rw [← liftVacant]; exact upTwo h))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    exact giveRep (u := 0) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (tail (shiftDeny (liftRep ..) bad)))
  exact rowZero (x := 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)

def moveSucc (hy : y < n) (hb : b < n) (e : sameAt y b ∈ Γ)
    (s : successor b x ∈ Γ) (bad : (successor y x).neg ∈ Γ) : Der n m Γ := by
  unfold successor at bad
  apply denyAll bad
  apply readSuccessor (u := 0) (y := b+1) (x := x+1) (by omega) (List.mem_cons_of_mem _ (by
    rw [← liftSuccessor]; exact upMem s))
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply denyImp (List.mem_cons_self ..)
    apply assertBelongs (i := 0) (j := b+1) (by omega) (by omega)
    · exact transportRight (i := 0) (j := y+1) (l := b+1) (by omega) (by omega) (by omega)
        (tail (tail (moreSame e))) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (List.mem_cons_self ..)
    apply useIff (A := belongsAt 0 (b+1)) (B := alternative 0 (x+1))
      (by simp) (List.mem_cons_self ..)
    exact clash (A := alternative 0 (x+1)) (List.mem_cons_self ..) (by simp)
  · apply denyImp (List.mem_cons_self ..)
    apply useReverse (A := belongsAt 0 (b+1)) (B := alternative 0 (x+1))
      (by simp) (List.mem_cons_self ..)
    apply assertSame (a := b+1) (b := y+1) (by omega) (by omega)
    · exact sameSymm (a := y+1) (b := b+1) (by omega) (by omega)
        (List.mem_cons_of_mem _ (tail (tail (moreSame e)))) (List.mem_cons_self ..)
    exact transportRight (i := 0) (j := b+1) (l := y+1) (by omega) (by omega) (by omega)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp)

private def withNext (hi : width i ≤ m) (hx : x < n)
    (l : row i 1 ∈ Γ) (r : row (.succ i) 0 ∈ Γ) (e : sameAt x 1 ∈ Γ)
    (hn : 1 < n) (next : Der n m (successor 0 x :: Γ)) : Der n m Γ :=
  cut (fitsSucc (by omega) hx) next (successorLaw hi hn (by omega) hx
    (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r) (List.mem_cons_of_mem _ e)
    (List.mem_cons_self ..))

def fromSucc (hi : width i ≤ m) (hx : x < n) (hy : y < n)
    (l : represents i x ∈ Γ) (r : represents (.succ i) y ∈ Γ)
    (bad : (successor y x).neg ∈ Γ) : Der n m Γ := by
  apply useRep l
  have rep := upMem r
  rw [liftRep] at rep
  apply useRep (tail rep)
  apply withNext hi (x := x+2) (by omega) (upTwo (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (moreSame (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by omega)
  exact moveSucc (y := y+2) (b := 0) (by omega) (by omega) (tail (List.mem_cons_self ..))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (tail (tail
      (shiftDeny (liftSuccessor ..) (shiftDeny (liftSuccessor ..) bad)))))

def toSucc (hi : width i ≤ m) (hx : x < n) (hy : y < n)
    (l : represents i x ∈ Γ) (s : successor y x ∈ Γ)
    (bad : (represents (.succ i) y).neg ∈ Γ) : Der n m Γ := by
  apply useRep l
  apply chooseRow (i := .succ i) hi
  apply withNext hi (x := x+2) (by omega)
    (List.mem_cons_of_mem _ (upMem (List.mem_cons_self ..))) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (by rw [← liftSame]; exact upMem (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (by omega)
  apply assertSame (a := y+2) (b := 0) (by omega) (by omega)
  · exact successorUnique (x := y+2) (y := 0) (a := x+2) (by omega) (by omega)
      (List.mem_cons_of_mem _ (by rw [← liftSuccessor]; exact upTwo (moreSucc s)))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  exact giveRep (u := 0) (by omega) (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (tail (shiftDeny (liftRep ..) (tail (shiftDeny (liftRep ..) bad)))))

end TimeTravelZF.Aux.Rows
