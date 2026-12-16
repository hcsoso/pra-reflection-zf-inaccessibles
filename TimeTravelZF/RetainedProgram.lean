import TimeTravelZF.TerminalProgram

/-! The retained seed slot can be read without replaying all the past boards.
A draw adds twice its count to the width while leaving the slot fixed.
A trip increases the width and the retained index by the same amount. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def growth : Move → Nat
  | .draw _ k => k+k
  | .trip .. => 0

private theorem inserted (N k x : Nat) (s : State) :
    (inserts N k x s).now.dots.length = s.now.dots.length + k := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    rw [inserts, ih]
    simp [State.birth]
    omega

theorem width_step {N : Nat} {s u : State} {m : Move} (h : step N s m = some u) (i : Nat) :
    u.now.dots.length + i = s.now.dots.length + growth m + nextSlot s u m i := by
  cases m with
  | draw x k =>
    simp only [step, draw, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    simp only [Minimum.roofs_width, Minimum.slot, inserted, growth, nextSlot, id_eq, Nat.add_assoc]
  | trip x z y t j =>
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [tripBoard, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
    obtain ⟨key,_,_,_,_,_,_,_,_,_,past,_,_,_,_,_,_,_,rfl⟩ := hb
    simp only [nextSlot, growth, paste, List.length_append, List.length_map]
    omega

theorem width_history {N : Nat} {s u : State} {h : List Move} (ok : run N s h = some u)
    (i : Nat) : u.now.dots.length + i =
      s.now.dots.length + (h.map growth).sum + retained N s h i := by
  induction h generalizing s i with
  | nil =>
    cases ok
    simp [retained]
  | cons m h ih =>
    obtain ⟨v,stepOk,rest⟩ := Option.bind_eq_some_iff.mp ok
    have a := width_step stepOk i
    have b := ih rest (nextSlot s v m i)
    simp only [retained, stepOk, Function.comp_apply, List.map_cons, List.sum_cons]
    omega

def boardWidth : Program 1 := Lists.size.apply₁ (leftCode.apply₁ rightCode)

theorem eval_boardWidth (s : State) :
    boardWidth.eval (Fin.cases s.code Fin.elim0) = s.now.dots.length := by
  simp only [boardWidth, app₁, State.code, Board.code, eval_rightCode, eval_leftCode,
    unpair_pair, Lists.eval_size]

private def countStep : Program 3 :=
  let m : Program 3 := .proj 0
  let k := rightCode.apply₁ (bodyP m)
  let old : Program 3 := .proj 1
  ifZero.apply₃ (tagP m) (add.apply₂ (add.apply₂ k k) old) old

private theorem eval_countStep (m : Move) (n p : Nat) :
    countStep.eval (three m.code n p) = growth m + n := by
  cases m <;> simp [countStep, growth, Move.code, app₃, app₂, eval_tagP, app₁, eval_bodyP,
    project, first₃, second₃, tag_node, body_node, eval_ifZero, eval_rightCode, eval_add]

def drawGrowth := Lists.fold (constNat 1 0) countStep

theorem eval_drawGrowth (h : List Move) (p : Nat) :
    drawGrowth.eval (two (tape h) p) = (h.map growth).sum := by
  have go (xs : List Move) :
      drawGrowth.eval (two (listCode Move.code xs) p) = (xs.map growth).sum := by
    induction xs with
    | nil => rfl
    | cons m xs ih =>
      unfold drawGrowth at *
      rw [listCode_cons, Lists.fold_cons, ih, eval_countStep, List.map_cons, List.sum_cons]
  rw [tape, go, List.map_reverse, List.sum_reverse]

/-- Inputs are the current state and the newest-first tape. -/
def retainedBase : Program 2 :=
  sub.apply₂ (boardWidth.apply₁ (.proj 0))
    (add.apply₂ (constNat 2 2) (drawGrowth.apply₂ (.proj 1) (constNat 2 0)))

theorem eval_retainedBase {N : Nat} {s : State} {h : List Move} (ok : run N (seed N) h = some s) :
    retainedBase.eval (two s.code (tape h)) = retained N (seed N) h 0 := by
  have a := width_history ok 0
  rw [show (seed N).now.dots.length = 2 from rfl] at a
  simp only [retainedBase, app₂, app₁, project, first₂, last₂, eval_boardWidth, eval_add,
    eval_constNat, eval_drawGrowth, eval_sub]
  omega

end TimeTravelZF.Aux.Replay.Numeric
