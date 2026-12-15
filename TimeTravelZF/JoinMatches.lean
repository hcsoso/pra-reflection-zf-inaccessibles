import TimeTravelZF.JoinCode

/-! A challenge travels down one component to the common coordinate
and back up the other. The new middle witness sits at slot 1. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F TimeTravelZF.Aux.Relation

namespace Der
variable {n m : Nat} {Γ : Ctx}

def challenge {A B : F} (bad : (A.imp B).all.neg ∈ Γ)
    (next : Der (n+1) m (A :: B.neg :: Γ.map lift)) : Der n m Γ := by
  apply denyAll bad
  apply denyImp (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons] at hx ⊢
  exact hx.imp_right (fun q => q.imp_right Or.inr)

end Der
namespace Join
open Der
variable {n m : Nat} {Γ : Ctx}

structure Opened (Γ : Ctx) : Prop where
  code : law 3 ∈ Γ
  closed : closedUnderMembers 4 ∈ Γ
  first : bisimAt 6 ∈ Γ
  second : bisimAt 5 ∈ Γ
  x : mem 2 4 ∈ Γ
  y : mem 1 4 ∈ Γ
  l : entry 6 2 0 ∈ Γ
  r : entry 5 1 0 ∈ Γ

private theorem tailTwo {A B C : F} (a : A ∈ Γ) : A ∈ B :: C :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a)

def forth (h : Opened Γ) (bad : (leftMatch 3 2 1).neg ∈ Γ) : Der (n+7) m Γ := by
  apply challenge (A := mem 0 3) (B := ex (conj (mem 0 3) (entry 5 1 0))) bad
  apply replyLeft (x := 3) (y := 1) (u := 0) (f := 7) (by omega) (by omega) (by omega)
    (upTwo h.first) (upTwo h.l) (List.mem_cons_self ..)
  apply replyRight (x := 3) (y := 2) (u := 0) (f := 7) (by omega) (by omega) (by omega)
    (upTwo (upTwo h.second)) (upTwo (upTwo h.r)) (List.mem_cons_self ..)
  apply instanceAt (A := conj (mem 0 5) (entry 7 3 0)) (Nat.succ_pos _)
    (upTwo (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  apply split (A := mem 0 4) (B := entry 6 2 0) (List.mem_cons_self ..)
  · exact clash (A := mem 0 4) (by simp) (List.mem_cons_self ..)
  · exact finish (i := 2) (j := 0) (by omega) (by omega)
      (tailTwo (upTwo (upTwo (upTwo h.code))))
      (tailTwo (upTwo (upTwo (upTwo h.closed))))
      (tailTwo (upTwo (upTwo (upTwo h.x)))) (tailTwo (upTwo (upTwo (upTwo h.y))))
      (tailTwo (upTwo (upTwo (List.mem_cons_self ..)))) (tailTwo (List.mem_cons_self ..))
      (tailTwo (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (tailTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (List.mem_cons_self ..)

def back (h : Opened Γ) (bad : (rightMatch 3 2 1).neg ∈ Γ) : Der (n+7) m Γ := by
  apply challenge (A := mem 0 2) (B := ex (conj (mem 0 4) (entry 5 0 1))) bad
  apply replyLeft (x := 2) (y := 1) (u := 0) (f := 6) (by omega) (by omega) (by omega)
    (upTwo h.second) (upTwo h.r) (List.mem_cons_self ..)
  apply replyRight (x := 4) (y := 2) (u := 0) (f := 8) (by omega) (by omega) (by omega)
    (upTwo (upTwo h.first)) (upTwo (upTwo h.l)) (List.mem_cons_self ..)
  apply instanceAt (A := conj (mem 0 6) (entry 7 0 3)) (Nat.succ_pos _)
    (upTwo (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  apply split (A := mem 0 5) (B := entry 6 0 2) (List.mem_cons_self ..)
  · exact clash (A := mem 0 5) (by simp) (List.mem_cons_self ..)
  · exact finish (i := 0) (j := 2) (by omega) (by omega)
      (tailTwo (upTwo (upTwo (upTwo h.code))))
      (tailTwo (upTwo (upTwo (upTwo h.closed))))
      (tailTwo (upTwo (upTwo (upTwo h.x)))) (tailTwo (upTwo (upTwo (upTwo h.y))))
      (tailTwo (List.mem_cons_self ..)) (tailTwo (upTwo (upTwo (List.mem_cons_self ..))))
      (tailTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (tailTwo (upTwo (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (List.mem_cons_self ..)

private theorem upFour {A B C D E : F} (h : A ∈ Γ) :
    A.lift ∈ B :: C :: D :: E :: Γ.map lift := tailTwo (upTwo h)

private theorem Opened.add (h : Opened Γ) (A : F) : Opened (A :: Γ) :=
  ⟨List.mem_cons_of_mem _ h.code, List.mem_cons_of_mem _ h.closed,
    List.mem_cons_of_mem _ h.first, List.mem_cons_of_mem _ h.second,
    List.mem_cons_of_mem _ h.x, List.mem_cons_of_mem _ h.y,
    List.mem_cons_of_mem _ h.l, List.mem_cons_of_mem _ h.r⟩

private def checkPair (code : law 2 ∈ Γ) (closed : closedUnderMembers 3 ∈ Γ)
    (first : bisimAt 5 ∈ Γ) (second : bisimAt 4 ∈ Γ)
    (pos : entry 2 1 0 ∈ Γ) (bad : (replies 2 1 0).neg ∈ Γ) : Der (n+6) m Γ := by
  apply openMiddle (i := 1) (j := 0) (by omega) (by omega) code pos
  let Δ := entry 6 2 0 :: entry 5 1 0 :: mem 2 4 :: mem 1 4 :: Γ.map lift
  have h : Opened Δ := ⟨upFour code, upFour closed, upFour first, upFour second,
    by simp [Δ], by simp [Δ], by simp [Δ], by simp [Δ]⟩
  apply split (A := leftMatch 3 2 1) (B := rightMatch 3 2 1) (upFour bad)
  · exact forth (h.add _) (List.mem_cons_self ..)
  · exact back (h.add _) (List.mem_cons_self ..)

def bisim (code : law 0 ∈ Γ) (closed : closedUnderMembers 1 ∈ Γ)
    (first : bisimAt 3 ∈ Γ) (second : bisimAt 2 ∈ Γ)
    (bad : (bisimAt 0).neg ∈ Γ) : Der (n+4) m Γ := by
  let A := imp (entry 2 1 0) (replies 2 1 0)
  apply denyAll (A := all A) bad
  apply challenge (A := entry 2 1 0) (B := replies 2 1 0) (List.mem_cons_self ..)
  have old {X : F} (h : X ∈ Γ) :
      X.lift.lift ∈ entry 2 1 0 :: (replies 2 1 0).neg :: (A.all.neg :: Γ.map lift).map lift :=
    upTwo (List.mem_cons_of_mem _ (upMem h))
  exact checkPair (old code) (old closed) (old first) (old second)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end Join
end TimeTravelZF.Aux
