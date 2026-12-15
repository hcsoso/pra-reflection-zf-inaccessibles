import TimeTravelZF.DrawIteration
import TimeTravelZF.ReplayProgram

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Draw
open Coding Game Stopping

private def board := rightCode.apply₁ (Program.proj (n := 3) 1)
private def dots := leftCode.apply₁ board
private def graph := leftCode.apply₁ (rightCode.apply₁ board)
private def ctl := rightCode.apply₁ (rightCode.apply₁ board)
private def budget := leftCode.apply₁ ctl
private def pin := rightCode.apply₁ ctl
private def base := leftCode.apply₁ (Program.proj (n := 3) 2)
private def count := rightCode.apply₁ (Program.proj (n := 3) 2)
private def no := constNat 3 0
private def yes := constNat 3 1

private def test (ce : Program 3) : Program 3 :=
  ifLt no count
    (ifLt base (Lists.size.apply₁ dots)
      (ifLt no (ce.apply₃ dots (rightCode.apply₁ graph) base)
        (ifLt no budget yes no) no) no) no

private theorem positive (xs : List Nat) : 0 < listCode id xs ↔ xs ≠ [] := by
  cases xs with
  | nil => simp
  | cons x xs => simp [node]

private def admissible (b : Board) (x k : Nat) : Prop :=
  0 < k ∧ x < b.dots.length ∧ b.ceilings x ≠ [] ∧ 0 < b.budget

private theorem eval_test (N : Nat) (s : State) (x k : Nat) :
    (test ceilings).eval (three N s.code (pair x k)) = 1 ↔ admissible s.now x k := by
  simp only [test, no, yes, count, base, dots, board, graph, budget, ctl, eval_ifLt,
    app₃, app₁, project, second₃, last₃, State.code, Board.code, graphCode,
    eval_constNat, eval_leftCode, eval_rightCode, unpair_pair, Lists.eval_size,
    eval_ceilings, positive, admissible]
  have gate (p : Prop) [Decidable p] (u : Nat) :
      (if p then u else 0) = 1 ↔ p ∧ u = 1 := by
    by_cases h : p <;> simp [h]
  simp only [gate, and_true]

private def checkPin : Program 3 :=
  ifOne budget (ifZero.apply₃ pin yes
    (Lists.member.apply₂ (rightCode.apply₁ graph) (pairCode.apply₂ base (pred.apply₁ pin)))) yes

private def permits (b : Board) (x : Nat) : Bool :=
  !(b.budget == 1) || b.pointer.all (fun p => b.below x p)

private theorem eval_checkPin (N : Nat) (s : State) (x k : Nat) :
    checkPin.eval (three N s.code (pair x k)) = 1 ↔ permits s.now x = true := by
  simp only [checkPin, yes, pin, base, board, graph, budget, ctl, eval_ifOne, eval_ifZero,
    app₃, app₂, app₁, project, second₃, last₃, State.code, Board.code, graphCode,
    eval_constNat, eval_leftCode, eval_rightCode, unpair_pair, eval_pred, eval_pairCode,
    permits]
  by_cases h : s.now.budget = 1
  · cases hp : s.now.pointer with
    | none => simp [h, optionNatCode]
    | some p => simp [h, optionNatCode, eval_below]
  · simp [h]

private def prepare : Program 3 :=
  let a := leftCode.apply₁ (Program.proj (n := 3) 1)
  let c := ifOne budget (pairCode.apply₂ (.proj 0) (succ.apply₁ base))
    (pairCode.apply₂ (pred.apply₁ budget) pin)
  pairCode.apply₂ a (pairCode.apply₂ dots (pairCode.apply₂ graph c))

private def ready (N : Nat) (s : State) (x : Nat) : State :=
  { s with now := { s.now with
    budget := if s.now.budget == 1 then N else s.now.budget - 1
    pointer := if s.now.budget == 1 then some x else s.now.pointer } }

private theorem eval_prepare (N : Nat) (s : State) (x k : Nat) :
    prepare.eval (three N s.code (pair x k)) = (ready N s x).code := by
  simp only [prepare, ready, dots, pin, base, board, graph, budget, ctl, eval_ifOne,
    app₂, app₁, project, first₃, second₃, last₃, State.code, Board.code,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pred, eval_pairCode, beq_iff_eq]
  split <;> rfl

private def execute (ok permitted init ins roofsP : Program 3) : Program 3 :=
  let mid := ins.apply₃ count (pairCode.apply₂ init base) (.proj 0)
  ifOne ok (ifOne permitted (succ.apply₁ (roofsP.apply₃ count mid (.proj 0))) no) no

private theorem eval_execute (ok permitted init ins roofsP : Program 3) (N c x k : Nat) :
    (execute ok permitted init ins roofsP).eval (three N c (pair x k)) =
      let ρ := three N c (pair x k)
      if ok.eval ρ = 1 then
        if permitted.eval ρ = 1 then
          roofsP.eval (three k (ins.eval (three k (pair (init.eval ρ) x) N)) N) + 1
        else 0
      else 0 := by
  simp only [execute, count, base, no, eval_ifOne, app₃, app₂, app₁, project,
    first₃, last₃, eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, eval_constNat]
  rfl

def program := execute (test ceilings) checkPin prepare insertRun roofRun

theorem correct (N : Nat) (s : State) (x k : Nat) :
    program.eval (three N s.code (pair x k)) = Replay.saved State.code (draw N s x k) := by
  rw [program, eval_execute]
  simp only [eval_prepare, eval_insertRun, eval_roofRun]
  by_cases ha : admissible s.now x k
  · rw [ite_eq_left ((eval_test N s x k).mpr ha)]
    by_cases hp : permits s.now x = true
    · rw [ite_eq_left ((eval_checkPin N s x k).mpr hp)]
      unfold admissible at ha
      unfold permits at hp
      simp [draw, guard, ha, hp, ready, Replay.saved]
    · rw [ite_eq_right (mt (eval_checkPin N s x k).mp hp)]
      unfold admissible at ha
      unfold permits at hp
      simp [draw, guard, ha, hp, Replay.saved] <;> rfl
  · rw [ite_eq_right (mt (eval_test N s x k).mp ha)]
    unfold admissible at ha
    simp [draw, guard, ha, Replay.saved] <;> rfl

end TimeTravelZF.Arithmetic.Program.Draw
