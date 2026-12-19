import TimeTravelZF.BoundaryTITransferApply
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer
open Aux Aux.F Aux.Der Aux.Rows Aux.Replay.Numeric
open Aux.Union (tail)

variable {n m x y : Nat} {Γ : Ctx} {t : Num}

def openPredecessor (hi : width t ≤ m) (hx : x < n) (hy : y < n)
    (l : represents t x ∈ Γ) (s : represents (.succ t) y ∈ Γ)
    (bad : (Rows.successor y x).neg ∈ Γ)
    (h : predecessor.bad.neg ∈ Γ) : Der n m Γ := by
  refine openPair (A := represents (.var 0) 1) (C := Rows.successor 0 1)
    (B := represents (.succ (.var 0)) 0) hi hx hy h ?_ ?_ ?_
  · rw [pairRep]; exact l
  · rw [pairRep]; exact s
  · rw [pairSucc]; exact bad

theorem pairInductive (t : Num) (x y : Nat) :
    atPair t x y (inductiveSet 1) = inductiveSet x := by
  have e (σ : Nat → Num) : (inductiveSet 1).substN σ = inductiveSet 1 :=
    substEmbed σ (ZF.Bisimulation.templates.translate (ZF.Omega.inductiveSet 1))
  unfold atPair F.inst F.instN
  rw [e,renameInductive,renameInductive]
  rfl

theorem pairBelongs (t : Num) (x y : Nat) :
    atPair t x y (belongsAt 0 1) = belongsAt y x := by
  unfold atPair F.inst F.instN
  have e (σ : Nat → Num) : (belongsAt 0 1).substN σ = belongsAt 0 1 := by
    unfold belongsAt
    rw [substEmbed]
  rw [e,Agreement.renameBelongs,Agreement.renameBelongs]
  rfl

def openInside (hi : width t ≤ m) (hx : x < n) (hy : y < n)
    (l : inductiveSet x ∈ Γ) (s : represents t y ∈ Γ)
    (bad : (belongsAt y x).neg ∈ Γ) (h : inside.bad.neg ∈ Γ) : Der n m Γ := by
  refine openPair (A := inductiveSet 1) (B := represents (.var 0) 0)
    (C := belongsAt 0 1) hi hx hy h ?_ ?_ ?_
  · rw [pairInductive]; exact l
  · rw [pairRep]; exact s
  · rw [pairBelongs]; exact bad

def useTwo {A B : F} (l : A ∈ Γ) (r : B.neg ∈ Γ)
    (h : (A.conj B.neg).neg ∈ Γ) : Der n m Γ := by
  refine split h ?_ ?_
  · exact clash (List.mem_cons_of_mem _ l) (List.mem_cons_self ..)
  · exact clash (List.mem_cons_of_mem _ r) (List.mem_cons_self ..)

def single {A B : F} (hx : x < n) (h : (A.conj B.neg).ex.neg ∈ Γ)
    (l : A.inst x ∈ Γ) (r : (B.inst x).neg ∈ Γ) : Der n m Γ := by
  refine instanceAt hx h ?_
  simp only [F.inst,F.rename]
  exact useTwo (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r) (List.mem_cons_self ..)

theorem instVacant (x : Nat) : (vacant 0).inst x = vacant x := by
  unfold F.inst
  rw [Aux.Trace.Op.renVacant]
  rfl

theorem instZero (x : Nat) : (represents .zero 0).inst x = represents .zero x := by
  unfold F.inst
  rw [renameRep]
  rfl

def openEmpty (hx : x < n) (l : vacant x ∈ Γ) (r : (represents .zero x).neg ∈ Γ)
    (h : empty.bad.neg ∈ Γ) : Der n m Γ := by
  refine single (A := vacant 0) (B := represents .zero 0) hx h ?_ ?_
  · rw [instVacant]; exact l
  · rw [instZero]; exact r

def openVacant (hx : x < n) (l : represents .zero x ∈ Γ) (r : (vacant x).neg ∈ Γ)
    (h : vacantOfZero.bad.neg ∈ Γ) : Der n m Γ := by
  refine single (B := vacant 0) (A := represents .zero 0) hx h ?_ ?_
  · rw [instZero]; exact l
  · rw [instVacant]; exact r

def openExistence (hi : width t ≤ m) (h : existence.bad.neg ∈ Γ)
    (next : Der (n+1) m (represents t 0 :: Γ.map F.lift)) : Der n m Γ := by
  refine instanceN (A := (represents (.var 0) 0).ex.neg) hi h ?_
  simp only [F.instN,F.substN,substRep]
  refine doubleNeg (List.mem_cons_self ..) (witness (List.mem_cons_self ..) ?_)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with a | b
  · exact List.mem_cons.mpr (.inl a)
  · exact List.mem_cons_of_mem _ (tail b)

def openOmega (hx : x < n) (hy : y < n) (l : leastInductive x ∈ Γ)
    (r : ((belongsAt y x).iff (hasIndex y)).neg ∈ Γ)
    (h : omega.bad.neg ∈ Γ) : Der n m Γ := by
  let A := (leastInductive 1).conj ((belongsAt 0 1).iff (hasIndex 0)).neg
  refine instanceAt (A := A.ex) hx h ?_
  refine instanceAt (A := A.rename (ZF.up (ZF.push x id))) hy (List.mem_cons_self ..) ?_
  have e : (A.rename (ZF.up (ZF.push x id))).inst y =
      (leastInductive x).conj ((belongsAt y x).iff (hasIndex y)).neg := by
    simp only [A,F.inst,F.iff,F.imp,hasIndex,F.rename,renameLeast,Agreement.renameBelongs,renameRep]
    rfl
  rw [e]
  exact useTwo (tail l) (tail r) (List.mem_cons_self ..)

end TimeTravelZF.Inaccessible.Induction.Transfer
