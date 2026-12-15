import TimeTravelZF.Birth

/-! A draw first makes k insertions and then k roofs. The budget is a
fixed parameter, while the slot used by the next insertion changes. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Draw
open Coding Game Stopping

/-- Number of updates, initial accumulator, budget. -/
def repeatStep (u : Program 2) : Program 3 :=
  .recNat (.proj 0) (u.apply₂ (.proj 1) (.proj 3))

private theorem advance (u : Program 2) (k a N : Nat) :
    (repeatStep u).eval (three (k+1) a N) =
      u.eval (two ((repeatStep u).eval (three k a N)) N) := rfl

private theorem startWithStep (u : Program 2) (k a N : Nat) :
    (repeatStep u).eval (three (k+1) a N) =
      (repeatStep u).eval (three k (u.eval (two a N)) N) := by
  induction k with
  | zero => rw [advance]; rfl
  | succ k ih => rw [advance, ih, advance u k]

private def roofStep (b : Program 3) : Program 2 :=
  b.apply₃ (.proj 1) (.proj 0) (constNat 2 0)

private theorem eval_roofStep (b : Program 3) (s N : Nat) :
    (roofStep b).eval (two s N) = b.eval (three N s 0) := by
  simp only [roofStep, app₃, project, first₂, last₂, eval_constNat]

def roofRun := repeatStep (roofStep birth)

theorem eval_roofRun (N k : Nat) (s : State) :
    roofRun.eval (three k s.code N) = (roofs N k s).code := by
  unfold roofRun
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [startWithStep, eval_roofStep, show 0 = optionNatCode none from rfl,
      eval_birth s N none, roofs, ih]

private def insertStep (b : Program 3) : Program 2 :=
  let s := leftCode.apply₁ (Program.proj (n := 2) 0)
  let x := rightCode.apply₁ (Program.proj (n := 2) 0)
  pairCode.apply₂ (b.apply₃ (.proj 1) s (succ.apply₁ x))
    (Lists.size.apply₁ (leftCode.apply₁ (rightCode.apply₁ s)))

private theorem eval_insertStep (b : Program 3) (s : State) (x N : Nat) :
    (insertStep b).eval (two (pair s.code x) N) =
      pair (b.eval (three N s.code (optionNatCode (some x)))) s.now.dots.length := by
  simp only [insertStep, app₃, app₂, app₁, project, first₂, last₂, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pairCode, State.code, Board.code, Lists.eval_size]
  rfl

def insertRun : Program 3 :=
  leftCode.apply₁ (repeatStep (insertStep birth))

theorem eval_insertRun (N k x : Nat) (s : State) :
    insertRun.eval (three k (pair s.code x) N) = (inserts N k x s).code := by
  unfold insertRun
  induction k generalizing s x with
  | zero =>
    rw [app₁, eval_leftCode]
    change (unpair (pair s.code x)).1 = s.code
    rw [unpair_pair]
  | succ k ih =>
    rw [app₁, startWithStep, eval_insertStep, eval_birth, inserts]
    exact ih _ _

end TimeTravelZF.Arithmetic.Program.Draw
