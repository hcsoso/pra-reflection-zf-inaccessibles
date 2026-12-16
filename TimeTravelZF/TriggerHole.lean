import TimeTravelZF.TriggerCredit

/-! A trigger takes one proof argument and no numerical environment.
The first representative is the newly supplied insert or roof. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

inductive Trigger where
  | left | right | collectAt (a : Nat)
  deriving DecidableEq

namespace Trigger
open F

def hole (C : ZF.Formula) : Trigger → F
  | .left => ex (conj (mem 0 1) ((embed C).rename (ZF.up Nat.succ)).neg)
  | .right => ex (conj (prec 0 1) (conj ((embed C).rename (ZF.up Nat.succ)) (mem 0 1).neg))
  | .collectAt a =>
    let D := Relation.atPair C 1 0 3
    ex (conj (mem 0 (a+2)) (conj (ex D) (neg (ex (conj (mem 0 2) D)))))

theorem insert_eq (i b : Nat) (C : ZF.Formula) :
    insertAt i b C = ex (conj (prec (i+1) 0) (conj (prec 0 (b+1))
      (conj (hole C .left).neg (hole C .right).neg))) := rfl

theorem collect_eq (a : Nat) (C : ZF.Formula) :
    collect a C = ex (hole C (.collectAt a)).neg := rfl

theorem credit (t : Trigger) {N : Nat} {C : ZF.Formula}
    (h : sourceGrade (embed C) + 3 ≤ N) : sourceGrade (hole C t) + 1 < N := by
  cases t <;> simp only [hole,Relation.atPair,← embed_rename,sourceGrade,grade_rename] <;> omega

theorem noNums (C : ZF.Formula) (t : Trigger) : (hole C t).num = 0 := by
  have zero (D : ZF.Formula) : (embed D).num = 0 := by
    induction D <;> simp [embed,F.num, *]
  cases t <;> simp [hole,F.num,Relation.atPair,embed_rename,zero]

variable {s : State} {w : Frame} {Γ : Ctx} {i b a : Nat} {C : ZF.Formula}

theorem insertWidths (fit : FitsFrame s w Γ) (h : (insertAt i b C).neg ∈ Γ) :
    (hole C .left).obj ≤ w.reps.length + 1 ∧ (hole C .right).obj ≤ w.reps.length + 1 := by
  have bound := (fit.2 _ h).1
  rw [insert_eq] at bound
  simp only [F.obj] at bound
  omega

theorem collectWidth (fit : FitsFrame s w Γ) (h : (collect a C).neg ∈ Γ) :
    (hole C (.collectAt a)).obj ≤ w.reps.length + 1 := by
  have bound := (fit.2 _ h).1
  rw [collect_eq] at bound
  simp only [F.obj] at bound
  omega

theorem prepare {t : Trigger} {v : Nat} (fit : FitsFrame s w Γ)
    (width : (hole C t).obj ≤ w.reps.length + 1)
    (live : ∀ i, i < s.now.dots.length → i < v)
    {u : State} (newSlot : v < u.now.dots.length) (kind : EntryKind) (code : Nat)
    (data : List Nat) :
    Prepared u ⟨kind,code,data,hole C t,v :: w.reps,[]⟩ := by
  refine ⟨width,by simp [noNums],?_⟩
  intro j hj
  have lt : j < (v :: w.reps).length := Nat.lt_of_lt_of_le hj width
  simp only [Frame.rep,List.getD,List.getElem?_eq_getElem lt,Option.getD_some]
  have member := List.getElem_mem lt
  rcases List.mem_cons.mp member with eq | old
  · exact eq.symm ▸ newSlot
  · exact Nat.lt_trans (live _ (fit.1 _ old)) newSlot

end Trigger
end TimeTravelZF.Aux.Replay
