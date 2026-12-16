import TimeTravelZF.EvidenceProgram
import TimeTravelZF.BatchProgram

/-! Return to a saved entry. Read the width from the current marker,
shift the incoming argument by this width, and prepend it to the frozen
inputs. The shared batch interpreter computes the output board. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game

def markWidth : Program 2 :=
  let ds := leftCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 2))
  let d := pred.apply₁ (Lists.lookup.apply₂ ds (.proj 1))
  Lists.size.apply₁ (rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ d)))

theorem eval_markWidth (s : State) (t : Nat) (d : Dot) (h : s.now.dots[t]? = some d) :
    markWidth.eval (two s.code t) = d.hist.length := by
  simp only [markWidth, State.code, Board.code, app₁, app₂, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, Lists.eval_lookup, h, Option.map,
    optionNatCode, eval_pred, Nat.add_sub_cancel, Dot.code, Lists.eval_size]

def returnCode (c : Resumption) :=
  pair (tape [c.move]) (pair (frameCode c.frame) (slotsCode c.inputs))

/-- Inputs are the board state, the saved denial and the argument.
Only the successful branch is used by the scheduler. -/
def callCode : Program 3 :=
  let p := rightCode.apply₁ (pred.apply₁ (.proj 1 : Program 3))
  let y := leftCode.apply₁ p
  let t := leftCode.apply₁ (rightCode.apply₁ p)
  let frozen := rightCode.apply₁ (rightCode.apply₁ p)
  let width := markWidth.apply₂ (.proj 0) t
  let pairP := fun a b : Program 3 => pairCode.apply₂ a b
  let payload := pairP y (pairP t (pairP y (pairP t (pred.apply₁ width))))
  let m := nodeCode.apply₂ (constNat 3 1) payload
  let inputs := nodeCode.apply₂ (sendCode.apply₂ (.proj 2) width) (rightCode.apply₁ frozen)
  pairP (nodeCode.apply₂ m (constNat 3 0)) (pairP (leftCode.apply₁ frozen) inputs)

private theorem saved_return (s : State) (y t : Nat) (w : Frame) (xs : Slots)
    (arg : Evidence) (d : Dot) (h : s.now.dots[t]? = some d) :
    callCode.eval (three s.code (evidenceCode (.saved y t w xs)) (evidenceCode arg)) =
      pair (tape [.trip y t y t (d.hist.length-1)])
        (pair (frameCode w) (node (evidenceCode (arg.send (d.hist.length + ·))) (slotsCode xs))) := by
  rw [saved_code]
  simp only [callCode, app₁, app₂, project, first₃, second₃, last₃, eval_constNat,
    eval_pred, show node 6 (pair y (pair t (pair (frameCode w) (slotsCode xs)))) - 1 =
      pair 6 (pair y (pair t (pair (frameCode w) (slotsCode xs)))) from rfl,
    eval_leftCode, eval_rightCode, unpair_pair, eval_markWidth s t d h,
    eval_sendCode, eval_pairCode, eval_nodeCode]
  rfl

theorem eval_callCode {N : Nat} {s : State} {denial arg : Evidence} {c : Resumption}
    (h : call N s denial arg = some c) :
    callCode.eval (three s.code (evidenceCode denial) (evidenceCode arg)) = returnCode c ∧
    step N s c.move = some c.out := by
  cases denial <;> try simp [call] at h
  case saved y t w xs =>
    cases hd : s.now.dots[t]? with
    | none => simp [hd] at h
    | some d =>
      cases hs : step N s (.trip y t y t (d.hist.length-1)) with
      | none => simp [hd, hs] at h
      | some u =>
        simp [hd, hs] at h
        subst c
        refine ⟨?_, hs⟩
        simp only [returnCode, slots_cons, slots_id, saved_return s y t w xs arg d hd]

theorem call_board {N : Nat} {s : State} {denial arg : Evidence} {c : Resumption}
    (h : call N s denial arg = some c) :
    runBlock.eval (three N (s.code+1)
      (unpair (callCode.eval (three s.code (evidenceCode denial) (evidenceCode arg)))).1) =
      c.out.code+1 := by
  obtain ⟨out, hs⟩ := eval_callCode h
  rw [out, returnCode, unpair_pair, eval_runBlock]
  change Arithmetic.Program.Replay.saved State.code
    ((step N s c.move).bind fun u => some u) = _
  rw [hs]
  rfl

end TimeTravelZF.Aux.Replay.Numeric
