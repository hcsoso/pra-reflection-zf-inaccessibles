import TimeTravelZF.Checker
import TimeTravelZF.LowerInstruction

/-! Save every visited source frame, including its actual context.
The checker visits a parent before its children. Reading the saved
frames newest first therefore produces both premise addresses before
their parent. Terminated runs contribute no extra frames. -/
set_option autoImplicit false
namespace TimeTravelZF.ZF.ScriptStack
open Arithmetic Arithmetic.Program Arithmetic.Stopping Coding Aux.Replay.Numeric.Lowering

def record (s : Option (List Frame)) (log : List Frame) : List Frame :=
  match s with
  | some (f :: _) => f :: log
  | _ => log

def trace : Nat → Option (List Frame) → List Frame → List Frame
  | 0, _, log => log
  | m+1, s, log => trace m (step s) (record s log)

theorem trace_last (m : Nat) (s : Option (List Frame)) (log : List Frame) :
    trace (m+1) s log = record (run m s) (trace m s log) := by
  induction m generalizing s log with
  | zero => rfl
  | succ m ih => exact ih (step s) (record s log)

theorem trace_empty (m : Nat) (log : List Frame) : trace m (some []) log = log := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

def logStep (advance : Program 1) : Program 1 :=
  let s := leftCode
  let log := rightCode
  let cell := pred.apply₁ s
  let next := ifZero.apply₃ cell log (nodeCode.apply₂ (tagP cell) log)
  pairCode.apply₂ (advance.apply₁ s) next

private theorem eval_record (advance : Program 1)
    (s : Option (List Frame)) (log : List Frame) :
    (logStep advance).eval (Fin.cases (pair (stateCode s) (stackCode log)) Fin.elim0) =
    pair (advance.eval (Fin.cases (stateCode s) Fin.elim0)) (stackCode (record s log)) := by
  simp only [logStep, app₁, app₂, app₃, eval_ifZero, eval_leftCode, eval_rightCode,
    unpair_pair, eval_pred, eval_nodeCode, eval_tagP, eval_pairCode]
  cases s with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons f rest =>
      simp only [stateCode, stackCode, Nat.add_sub_cancel, tag_node, record]
      rw [ite_eq_right (show node (frameCode f) (stackCode rest) ≠ 0 from node_ne_nil _ _)]

def logRun (advance : Program 1) : Program 2 :=
  .recNat (pairCode.apply₂ (.proj 0) (.zero 1)) ((logStep advance).apply₁ (.proj 1))

theorem eval_logRun (advance : Program 1)
    (ha : ∀ s, advance.eval (Fin.cases (stateCode s) Fin.elim0) = stateCode (step s))
    (m : Nat) (s : Option (List Frame)) :
    (logRun advance).eval (two m (stateCode s)) =
      pair (stateCode (run m s)) (stackCode (trace m s [])) := by
  induction m with
  | zero =>
    change pairCode.eval (two (stateCode s) 0) = _
    rw [eval_pairCode]
    rfl
  | succ m ih =>
    change (logStep advance).eval (Fin.cases ((logRun advance).eval (two m (stateCode s))) Fin.elim0) = _
    rw [ih, eval_record, ha, run_succ_last, trace_last]

def fromScript (advance : Program 1) : Program 1 :=
  let f := pairCode.apply₂ (.proj 0) (pairCode.apply₂ (.zero 1) (.zero 1))
  let s := succ.apply₁ (nodeCode.apply₂ f (.zero 1))
  rightCode.apply₁ ((logRun advance).apply₂ (.proj 0) s)

def frames (p : Nat) := trace p (some [⟨p,0,[]⟩]) []

theorem eval_fromScript (advance : Program 1)
    (ha : ∀ s, advance.eval (Fin.cases (stateCode s) Fin.elim0) = stateCode (step s))
    (p : Nat) :
    (fromScript advance).eval (Fin.cases p Fin.elim0) = stackCode (frames p) := by
  have initial : succ.eval (Fin.cases (nodeCode.eval (two
      (pairCode.eval (two p (pairCode.eval (two 0 0)))) 0)) Fin.elim0) =
      stateCode (some [⟨p,0,[]⟩]) := by
    rw [eval_pairCode, eval_pairCode, eval_nodeCode]
    rfl
  change rightCode.eval (Fin.cases ((logRun advance).eval (two p
    (succ.eval (Fin.cases (nodeCode.eval (two
      (pairCode.eval (two p (pairCode.eval (two 0 0)))) 0)) Fin.elim0)))) Fin.elim0) = _
  rw [initial, eval_logRun advance ha, eval_rightCode, unpair_pair]
  rfl

def frameTrace := fromScript (scriptStep (Rule.expandProgram axiomCode))

theorem eval_frameTrace (p : Nat) :
    frameTrace.eval (Fin.cases p Fin.elim0) = stackCode (frames p) :=
  eval_fromScript _ (eval_scriptStep _ (Rule.eval_expandProgram axiomCode eval_axiomCode)) p

end TimeTravelZF.ZF.ScriptStack
