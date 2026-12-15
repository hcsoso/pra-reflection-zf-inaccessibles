import TimeTravelZF.ScriptStack
import TimeTravelZF.ProgramEval
import TimeTravelZF.ArityProgram
import TimeTravelZF.ContextProgram

/-!
# Bounded iteration of the script checker

A state code distinguishes failure (zero), success (one), and a nonempty stack.
Only the nonempty case needs a local rule program. The iteration count is the
original proof code, including on malformed input.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.ScriptStack

open Coding (pair node)

def frameCode (f : Frame) : Nat := pair f.code (pair f.vars (contextCode f.ctx))

def stackCode : List Frame → Nat
  | [] => 0
  | f :: rest => node (frameCode f) (stackCode rest)

def stateCode : Option (List Frame) → Nat
  | none => 0
  | some xs => stackCode xs + 1

theorem success_iff (s : Option (List Frame)) : stateCode s = 1 ↔ s = some [] := by
  cases s with
  | none => simp [stateCode]
  | some xs => cases xs <;> simp [stateCode, stackCode, node]

theorem run_succ_last (m : Nat) (s : Option (List Frame)) :
    run (m + 1) s = step (run m s) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => exact ih (step s)

end TimeTravelZF.ZF.ScriptStack

namespace TimeTravelZF.Arithmetic.Program

open Coding (node pair)
open Stopping (two three)
open ZF (contextCode Context)
open ZF.ScriptStack

variable (expandProg : Program 2)
variable (realizes : ∀ (f : Frame) (rest : List Frame),
  expandProg.eval (two (frameCode f) (stackCode rest)) = stateCode (step (some (f :: rest))))

/-- Strip the state tag before reading the stack cell. The two terminal codes
are fixed points of the transition. -/
def scriptStep : Program 1 :=
  let cell := pred
  let head := (leftCode.apply₁ pred).apply₁ cell
  let tail := (rightCode.apply₁ pred).apply₁ cell
  ifZero.apply₃ cell (.proj 0) (expandProg.apply₂ head tail)

include realizes in
theorem eval_scriptStep (s : Option (List Frame)) :
    (scriptStep expandProg).eval (Fin.cases (stateCode s) Fin.elim0) = stateCode (step s) := by
  cases s with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons f rest =>
      let cell := node (frameCode f) (stackCode rest)
      let ρ : Fin 1 → Nat := Fin.cases cell Fin.elim0
      change ifZero.eval (three cell (cell + 1) (expandProg.eval (two
        ((leftCode.apply₁ pred).eval ρ) ((rightCode.apply₁ pred).eval ρ)))) = _
      have fields := eval_fields_node (frameCode f) (stackCode rest)
      rw [eval_ifZero, ite_eq_right (show cell ≠ 0 from Coding.node_ne_nil _ _)]
      have hd : (leftCode.apply₁ pred).eval ρ = frameCode f := fields.1
      have tl : (rightCode.apply₁ pred).eval ρ = stackCode rest := fields.2
      rw [hd, tl, realizes]

/-- Iterate the top transition on the second input as many times as the first input. -/
def scriptRun : Program 2 :=
  .recNat (.proj 0) ((scriptStep expandProg).apply₁ (.proj 1))

include realizes in
theorem eval_scriptRun (m : Nat) (s : Option (List Frame)) :
    (scriptRun expandProg).eval (two m (stateCode s)) = stateCode (run m s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (scriptStep expandProg).eval
      (Fin.cases ((scriptRun expandProg).eval (two m (stateCode s))) Fin.elim0) = _
    rw [ih, eval_scriptStep expandProg realizes, run_succ_last]

private def initialState : Program 2 :=
  let frame := pairCode.apply₂ (.proj 0) (pairCode.apply₂ (.zero 2) (.proj 1))
  succ.apply₁ (nodeCode.apply₂ frame (.zero 2))

private theorem eval_initialState (p : Nat) (Γ : Context) :
    initialState.eval (two p (contextCode Γ)) = stateCode (some [⟨p, 0, Γ⟩]) := by
  change Nat.succ (nodeCode.eval (two (pairCode.eval
    (two p (pairCode.eval (two 0 (contextCode Γ))))) 0)) = _
  rw [eval_pairCode, eval_pairCode, eval_nodeCode]
  rfl

private def successTest : Program 1 :=
  ifZero.apply₃ (.proj 0) (.zero 1) (ifZero.apply₃ pred (constNat 1 1) (.zero 1))

private theorem eval_successTest (v : Nat) :
    successTest.eval (Fin.cases v Fin.elim0) = 1 ↔ v = 1 := by
  change ifZero.eval (three v 0 (ifZero.eval (three
    (pred.eval (Fin.cases v Fin.elim0)) 1 0))) = 1 ↔ _
  rw [eval_ifZero, eval_ifZero, eval_pred]
  split <;> first | omega | split <;> omega

/-- Check a single obligation in a context containing no free variables in scope. -/
def scriptAccept : Program 2 :=
  successTest.apply₁ ((scriptRun expandProg).apply₂ (.proj 0) initialState)

include realizes in
theorem eval_scriptAccept (p : Nat) (Γ : Context) :
    (scriptAccept expandProg).eval (two p (contextCode Γ)) = 1 ↔ accepts p 0 Γ = true := by
  change successTest.eval (Fin.cases ((scriptRun expandProg).eval
    (two p (initialState.eval (two p (contextCode Γ))))) Fin.elim0) = 1 ↔ _
  rw [eval_successTest, eval_initialState, eval_scriptRun expandProg realizes, success_iff,
    run_iff (by simp [weight]), accepts_iff]
  simp only [All, Valid, and_true]

/-- A proof of the conclusion refutes the singleton context containing its negation. -/
private def denial : Program 1 :=
  nodeCode.apply₂ (nodeCode.apply₂ (constNat 1 2) (.proj 0)) (.zero 1)

private theorem eval_denial (A : ZF.Formula) :
    denial.eval (Fin.cases A.code Fin.elim0) = contextCode [A.neg] := by
  change nodeCode.eval (two (nodeCode.eval (two 2 A.code)) 0) = _
  rw [eval_nodeCode, eval_nodeCode]
  rfl

/-- Check arbitrary numerical inputs in proof-code, conclusion-code order. -/
def proofZF : Program 2 :=
  let closed := scopedZF.apply₂ (.zero 2) (.proj 1)
  let check := (scriptAccept expandProg).apply₂ (.proj 0) (denial.apply₁ (.proj 1))
  ifZero.apply₃ closed (.zero 2) check

include realizes in
theorem eval_proofZF (p a : Nat) :
    (proofZF expandProg).eval (two p a) = 1 ↔ ZF.PrfZF p a = true := by
  change ifZero.eval (three (scopedZF.eval (two 0 a)) 0
    ((scriptAccept expandProg).eval (two p (denial.eval (Fin.cases a Fin.elim0))))) = 1 ↔ _
  rw [eval_ifZero, ← proves_eq]
  by_cases yes : ∃ A : ZF.Formula, A.code = a ∧ A.Scoped 0
  · have guardOk := (eval_scopedZF 0 a).mpr yes
    obtain ⟨A, rfl, scope⟩ := yes
    rw [guardOk, eval_denial, ite_eq_right (by decide : (1 : Nat) ≠ 0),
      eval_scriptAccept expandProg realizes]
    simp [proves, scope]
  · rw [(eval_scopedZF_zero 0 a).mpr yes, ite_eq_left rfl]
    unfold proves
    cases h : ZF.Formula.decode a with
    | none => simp
    | some A =>
      have openA : ¬ A.Scoped 0 := fun ha ↦ yes ⟨A, ZF.Formula.decode_some.mp h, ha⟩
      simp [openA]

/-- Refutation uses the same stack transition with the empty initial context. -/
def contradictionTest : Program 1 :=
  (scriptAccept expandProg).apply₂ (.proj 0) (.zero 1)

include realizes in
theorem eval_contradictionTest (p : Nat) :
    (contradictionTest expandProg).eval (Fin.cases p Fin.elim0) = 1 ↔
      ZF.ContradictionZF p = true := by
  change (scriptAccept expandProg).eval (two p (contextCode [])) = 1 ↔ _
  rw [eval_scriptAccept expandProg realizes, contradiction_eq]

end TimeTravelZF.Arithmetic.Program
