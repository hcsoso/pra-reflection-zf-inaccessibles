import TimeTravelZF.InaccessibleTrip
import TimeTravelZF.ZeroSchedule
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

open Arithmetic.PRLogic

def game (n : Nat) : GameCode := ⟨Zero.PR.snocCode,Machine.legality n⟩

theorem stopping_iff (n : Nat) (f : Program 3) :
    (stop (game n) f).Holds Fin.elim0 ↔
      ∀ a b, ∃ i, ¬ legalCode n (b+1)
        ((history Zero.PR.snocCode f).eval (three i (b+1) a)) = true := by
  simp only [stop,GameCode.accepts,game,Formula.neg,Formula.Holds,Term.eval_binary]
  change (∀ a b, ∃ i, ¬ (Machine.legality n).eval (two (b+1)
    ((history Zero.PR.snocCode f).eval (three i (b+1) a))) = 1) ↔ _
  simp only [Machine.legalityOK]

/-- Semantic transfer of a single stopping instance. BoundaryBase supplies
the corresponding internal PRA deduction in Deduction.Base.stopTransfer. -/
theorem transferStop (f : Program 3)
    (stops : (stop (game 0) (Zero.PR.translator f)).Holds Fin.elim0) :
    (stop (onHistories boardMoves.legal) f).Holds Fin.elim0 := by
  rw [stop_iff legal_correct]
  intro a b
  obtain ⟨i,reject⟩ := (stopping_iff _ _).mp stops a (b+1)
  exact ⟨i,fun ok => reject (Zero.PR.singlePrefix ok)⟩

def proper : Program 2 :=
  let x : Program 2 := .proj 0
  let y : Program 2 := .proj 1
  let u := Lists.size.apply₁ x
  let v := Lists.size.apply₁ y
  andP (Machine.ltP u v) (equalP (Lists.drop.apply₂ (sub.apply₂ v u) y) x)

theorem tape_inj {h k : List Move} (e : tape h = tape k) : h = k := by
  have hv := decode_iff.mpr e
  rw [decode_iff.mpr (rfl : tape k = tape k)] at hv
  exact (Option.some.inj hv).symm

theorem proper_iff (h k : List Move) :
    proper.eval (two (tape h) (tape k)) = 1 ↔ Proper h k := by
  simp only [proper,eval_andP,Machine.ltOK,eval_equalP,app₁,app₂,project,first₂,last₂,
    tape,Lists.eval_size,List.length_reverse,eval_sub,Lists.eval_drop]
  constructor
  · rintro ⟨lt,eq⟩
    have he : (k.reverse.drop (k.length-h.length)).reverse = h := by
      apply tape_inj
      rw [tape,List.reverse_reverse]
      exact eq
    refine ⟨(k.reverse.take (k.length-h.length)).reverse,?_,?_⟩
    · apply List.length_pos_iff.mp
      rw [List.length_reverse,List.length_take,List.length_reverse]
      omega
    · conv => rhs; lhs; rw [← he]
      rw [← List.reverse_append,List.take_append_drop,List.reverse_reverse]
  · rintro ⟨b,ne,rfl⟩
    have pos := List.length_pos_iff.mpr ne
    rw [List.length_append,List.reverse_append,Nat.add_sub_cancel_left,
      ← List.length_reverse (as := b),List.drop_left]
    exact ⟨by simp [pos],rfl⟩

end TimeTravelZF.Inaccessible
