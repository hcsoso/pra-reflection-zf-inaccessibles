import TimeTravelZF.RegularDispatch

/-! The minimum stack is built in increasing order. The last record of
a nonempty stage captures the entire previous list. The old slots have
identity transport, so no traversal of their frozen contents is needed. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.MinPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

def initial : Program 1 := nodeCode.apply₂ leftCode (constNat 1 0)

def nextFrame : Program 2 :=
  let z := constNat 2 0
  let env := bindings.apply₁ (.proj 1 : Program 2)
  let nums := nodeCode.apply₂ (.proj 0) (rightCode.apply₁ env)
  let data := pairCode.apply₂ (leftCode.apply₁ env) nums
  pairCode.apply₂ (constNat 2 2) (pairCode.apply₂ z (pairCode.apply₂ z data))

theorem eval_nextFrame (j : Nat) (w : Frame) (A : F) :
    nextFrame.eval (two j (frameCode w)) = frameCode (Least.frame w A j) := by
  simp only [nextFrame, app₁, app₂, project, first₂, last₂, eval_bindings, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pairCode, eval_constNat, eval_nodeCode]
  rfl

def push : Program 3 :=
  let j : Program 3 := .proj 0
  let prev : Program 3 := .proj 1
  let data := rightCode.apply₁ (.proj 2 : Program 3)
  let y := add.apply₂ (leftCode.apply₁ data) j
  let frame := nextFrame.apply₂ j (rightCode.apply₁ data)
  let record := fixed 6 (mk y (mk (inc y 1) (mk frame prev)))
  Lists.append.apply₂ prev (cons record (lit 0))

def stackCode : Program 2 := .recNat initial push

def env (width : Nat) (w : Frame) (d : Evidence) :=
  pair (evidenceCode d) (pair width (frameCode w))

private theorem slots_append (xs ys : Slots) :
    Lists.append.eval (two (slotsCode xs) (slotsCode ys)) = slotsCode (xs ++ ys) := by
  simp only [slotsCode, Lists.eval_append, List.map_append]

private theorem push_eq (j width w d prev : Nat) :
    push.eval (three j prev (pair d (pair width w))) =
      let y := width+j
      Lists.append.eval (two prev (node (node 6 (pair y (pair (y+1)
        (pair (nextFrame.eval (two j w)) prev)))) 0)) := by
  simp only [push, fixed, mk, inc, cons, lit, app₁, app₂, project, first₃, second₃, last₃,
    eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_add, eval_pairCode,
    eval_nodeCode]

theorem eval_stackCode (N : Nat) (b : State) (w : Frame) (A : F) (d : Evidence) (j : Nat) :
    stackCode.eval (two j (env b.now.dots.length w d)) = slotsCode (Least.stack N b w A d j) := by
  induction j with
  | zero =>
    change initial.eval (Fin.cases (env b.now.dots.length w d) Fin.elim0) = _
    simp only [initial, env, app₂, eval_leftCode, unpair_pair, eval_constNat, eval_nodeCode,
      Least.stack, slots_cons, send_same]
    rfl
  | succ j ih =>
    change push.eval (three j (stackCode.eval (two j (env b.now.dots.length w d)))
      (env b.now.dots.length w d)) = _
    rw [ih, env, push_eq, eval_nextFrame j w A]
    conv => rhs; arg 1; rw [Least.stack]
    dsimp only
    rw [← slots_append, slots_id, slots_cons, saved_code]
    rfl

theorem eval_startStack (N : Nat) (s : State) (x k : Nat) (w : Frame) (A : F) (d : Evidence) :
    stackCode.eval (two (k+1) (env (s.now.dots.length+(k+2)) w d)) =
      slotsCode (Least.stack N (Minimum.start N s x k) w A d (k+1)) := by
  have width := Minimum.start_slot N s x k 0
  simp only [Minimum.slot, Nat.add_zero] at width
  rw [← width, eval_stackCode N _ w A]

end TimeTravelZF.Aux.Replay.Numeric.MinPlan
