import TimeTravelZF.InaccessibleDraw
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

theorem decode_zero : Move.decode 0 = none := by
  cases e : Move.decode 0 with
  | none => rfl
  | some a =>
    have eq := Move.decode_iff.mp e
    cases a <;> exact False.elim (Nat.succ_ne_zero _ eq)

theorem decode_draw (h : Nat) : Move.decode (node 0 h) = (decodeBatch h).map Move.draw := by
  unfold decodeBatch
  cases e : Move.decode (node 0 h) with
  | none => rfl
  | some a =>
    have eq := Move.decode_iff.mp e
    cases a with
    | draw => rfl
    | descend | travel => have := (fields eq).1; contradiction

theorem decode_other (k h : Nat) : Move.decode (node (k+3) h) = none := by
  cases e : Move.decode (node (k+3) h) with
  | none => rfl
  | some a =>
    have eq := Move.decode_iff.mp e
    cases a <;> have := (fields eq).1 <;> omega

def choose (d r t : Program 3) : Program 3 :=
  let i : Program 3 := .proj 0
  let c := leftCode.apply₁ (pred.apply₁ i)
  let a := rightCode.apply₁ (pred.apply₁ i)
  let use := fun f : Program 3 => f.apply₃ arg (pred.apply₁ (.proj 1)) a
  let fail := constNat 3 0
  ifZero.apply₃ (.proj 1) fail (ifZero.apply₃ i fail (ifZero.apply₃ c (use d)
    (ifOne c (use r) (ifOne (pred.apply₁ c) (use t) fail))))

theorem chooseOK (d r t : Program 3) (k h s N : Nat) :
    (choose d r t).eval (three (node k h) (s+1) N) =
      if k = 0 then d.eval (three N s h)
      else if k = 1 then r.eval (three N s h)
      else if k-1 = 1 then t.eval (three N s h) else 0 := by
  simp only [choose,arg,app₃,app₁,project,first₃,second₃,last₃,eval_ifOne,eval_ifZero,
    eval_constNat,eval_pred,node,Nat.succ_ne_zero,Nat.add_sub_cancel,eval_leftCode,
    eval_rightCode,unpair_pair,↓reduceIte]

def TripOK (n : Nat) (t : Program 3) : Prop :=
  ∀ N (s : State) x z w j, t.eval (three N s.code (pair x (pair z (pair w j)))) =
    saved (travel n N s x z w j)

def advance (n : Nat) (t : Program 3) := choose (drawCode n) (descendCode n) t

theorem complete {n : Nat} {t : Program 3} (hor : TripOK n t) :
    Correct n (init n) (advance n t) := by
  refine ⟨initOK n,?_⟩
  intro i s N
  cases s with
  | none => rfl
  | some b =>
    cases i with
    | zero =>
      rw [resume,Option.bind_some,decode_zero]
      rfl
    | succ i =>
      obtain ⟨k,h,eq⟩ : ∃ k h, i+1 = node k h :=
        ⟨_,_,congrArg Nat.succ (pair_unpair i).symm⟩
      rw [eq,advance,saved,chooseOK,resume,Option.bind_some]
      rcases k with _ | _ | _ | k
      · rw [decode_draw]
        rw [drawOK]
        cases decodeBatch h <;> rfl
      · have e : Move.decode (node 1 h) = some (.descend h) := Move.decode_iff.mpr rfl
        rw [e]
        exact descendOK n N b h
      · obtain ⟨x,y,rfl⟩ : ∃ x y, h = pair x y := ⟨_,_,(pair_unpair h).symm⟩
        obtain ⟨z,u,rfl⟩ : ∃ z u, y = pair z u := ⟨_,_,(pair_unpair y).symm⟩
        obtain ⟨w,j,rfl⟩ : ∃ w j, u = pair w j := ⟨_,_,(pair_unpair u).symm⟩
        have e : Move.decode (node 2 (pair x (pair z (pair w j)))) =
            some (.travel x z w j) := Move.decode_iff.mpr rfl
        rw [e]
        exact hor N b x z w j
      · rw [decode_other]
        simp [saved] <;> rfl

end Machine
end TimeTravelZF.Inaccessible
