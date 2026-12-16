import TimeTravelZF.SourceAssembly
import TimeTravelZF.ListPrograms

/-! The second pass consumes the saved frames. Its accumulator is the
stack of completed premise addresses. -/
set_option autoImplicit false
namespace TimeTravelZF.ZF.ScriptStack
open Arithmetic Arithmetic.Program Arithmetic.Stopping Coding Aux.Replay.Numeric.Lowering

def action (combine : Program 2) (f : Frame) (s : Nat) :=
  combine.eval (two (frameCode f) s)

def consume (combine : Program 2) : Program 1 :=
  let log := leftCode
  let s := rightCode
  let rest := bodyP log
  let next := combine.apply₂ (tagP log) s
  ifZero.apply₃ log (.proj 0) (pairCode.apply₂ rest next)

theorem eval_consume (combine : Program 2) (f : Frame) (log : List Frame) (s : Nat) :
    (consume combine).eval (Fin.cases (pair (stackCode (f :: log)) s) Fin.elim0) =
      pair (stackCode log) (action combine f s) := by
  have hn : node (frameCode f) (stackCode log) ≠ 0 := node_ne_nil _ _
  simp only [consume, stackCode, app₃, app₂, eval_leftCode, eval_rightCode, unpair_pair,
    eval_ifZero, hn, ↓reduceIte, eval_tagP, eval_bodyP, tag_node, body_node, eval_pairCode, action]

def repeatP (f : Program 1) : Program 2 :=
  .recNat (.proj 0) (f.apply₁ (.proj 1))

theorem repeat_succ (f : Program 1) (n x : Nat) :
    (repeatP f).eval (two (n+1) x) =
      f.eval (Fin.cases ((repeatP f).eval (two n x)) Fin.elim0) := rfl

theorem repeat_first (f : Program 1) (n x : Nat) :
    (repeatP f).eval (two (n+1) x) =
    (repeatP f).eval (two n (f.eval (Fin.cases x Fin.elim0))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeat_succ f (n+1), ih, repeat_succ f n]

def pass (combine : Program 2) := repeatP (consume combine)

theorem eval_pass (combine : Program 2) (log : List Frame) (s : Nat) :
    (pass combine).eval (two log.length (pair (stackCode log) s)) =
      pair 0 (log.foldl (fun acc f => action combine f acc) s) := by
  unfold pass
  induction log generalizing s with
  | nil => rfl
  | cons f log ih =>
    rw [List.length_cons, repeat_first, eval_consume, ih, List.foldl_cons]

theorem stack_list (log : List Frame) : stackCode log = listCode frameCode log := by
  induction log <;> simp [stackCode, *]

def assembleP (combine : Program 2) : Program 1 :=
  let initial := pairCode.apply₂ (.proj 0) (.zero 1)
  rightCode.apply₁ ((pass combine).apply₂ Lists.size initial)

theorem eval_assembleP (combine : Program 2) (log : List Frame) :
    (assembleP combine).eval (Fin.cases (stackCode log) Fin.elim0) =
      assemble (action combine) log := by
  have len : Lists.size.eval (Fin.cases (stackCode log) Fin.elim0) = log.length := by
    rw [stack_list, Lists.eval_size]
  change rightCode.eval (Fin.cases ((pass combine).eval (two
    (Lists.size.eval (Fin.cases (stackCode log) Fin.elim0))
    (pairCode.eval (two (stackCode log) 0)))) Fin.elim0) = _
  rw [len, eval_pairCode, eval_pass, eval_rightCode, unpair_pair]
  rfl

def compilerWith (traceP : Program 1) (combine : Program 2) :=
  tagP ((assembleP combine).apply₁ traceP)

theorem eval_compilerWith (traceP : Program 1) (combine : Program 2) (p v : Nat)
    (h : traceP.eval (Fin.cases p Fin.elim0) = stackCode (frames p))
    (built : Builds (action combine) [⟨p,0,[]⟩] [v]) :
    (compilerWith traceP combine).eval (Fin.cases p Fin.elim0) = v := by
  have finished := assemble_trace _ built (m := p) (by simp [weight]) []
  change assemble (action combine) (frames p) = node v 0 at finished
  rw [compilerWith, eval_tagP, app₁, h, eval_assembleP, finished, tag_node]

def compiler (combine : Program 2) := compilerWith frameTrace combine

theorem eval_compiler (combine : Program 2) (p v : Nat)
    (built : Builds (action combine) [⟨p,0,[]⟩] [v]) :
    (compiler combine).eval (Fin.cases p Fin.elim0) = v :=
  eval_compilerWith _ _ _ _ (eval_frameTrace p) built

end TimeTravelZF.ZF.ScriptStack
