import TimeTravelZF.ReplayLaws
import TimeTravelZF.Schemes
import TimeTravelZF.ParamCourse
import TimeTravelZF.ProgramEval

/-!
# A primitive recursive driver for legal histories

Each table entry stores the resulting game state, with a one-unit offset.
Zero is absorbing failure. The fixed parameter is the starting budget.
Only the prefix indicated by the first coordinate of a node supplies the
state. No legal-play hypothesis is needed to justify the lookup.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Replay
open Coding Stopping Game

def saved (enc : State → Nat) : Option State → Nat
  | none => 0
  | some s => enc s + 1

/-- The last argument is the move payload, including the explicit pivot of a trip. -/
structure Local (enc : State → Nat) (init : Program 1) (d t : Program 3) : Prop where
  initial : ∀ N, init.eval (Fin.cases N Fin.elim0) = enc (seed N)
  draw : ∀ N s x k, d.eval (three N (enc s) (pair x k)) = saved enc (Game.draw N s x k)
  trip : ∀ N s x z y a j, t.eval (three N (enc s) (pair x (pair z (pair y (pair a j))))) =
    saved enc (Game.trip N s x z y a j)

private def off (x : Program 3) := pred.apply₁ x

/-- Arguments are budget, saved state with offset, and the last move code. -/
def advance (d t : Program 3) : Program 3 :=
  let s : Program 3 := .proj 1
  let m : Program 3 := .proj 2
  let tag := leftCode.apply₁ (off m)
  let pay := rightCode.apply₁ (off m)
  let use := fun f : Program 3 ↦ f.apply₃ (.proj 0) (off s) pay
  let no := constNat 3 0
  ifZero.apply₃ s no (ifZero.apply₃ m no
    (ifZero.apply₃ tag (use d) (ifZero.apply₃ (off tag) (use t) no)))

variable {enc : State → Nat} {init : Program 1} {d t : Program 3}

private theorem advance_node (N k c p : Nat) (d t : Program 3) :
    (advance d t).eval (three N (k+1) (node c p)) =
      if c = 0 then d.eval (three N k p)
      else if c - 1 = 0 then t.eval (three N k p) else 0 := by
  simp only [advance, off, app₁, app₃, project, first₃, second₃, last₃,
    eval_ifZero, eval_pred, eval_constNat, Nat.succ_ne_zero,
    show node c p ≠ 0 from node_ne_nil c p, ↓reduceIte,
    show node c p - 1 = pair c p from rfl, Nat.add_sub_cancel, eval_leftCode,
    eval_rightCode, unpair_pair]

theorem eval_advance (h : Local enc init d t) (N : Nat) (s : Option State) (m : Nat) :
    (advance d t).eval (three N (saved enc s) m) = saved enc (resume N s m) := by
  cases s with
  | none => rfl
  | some s =>
    cases m with
    | zero => rfl
    | succ m =>
      obtain ⟨c, p, eq⟩ : ∃ c p, m+1 = node c p :=
        ⟨_, _, congrArg Nat.succ (pair_unpair m).symm⟩
      rw [eq, saved, advance_node, resume]
      rcases c with _ | _ | k
      · rw [move_draw]
        have e := h.draw N s (unpair p).1 (unpair p).2
        rw [pair_unpair] at e
        exact e
      · rw [move_trip]
        let a := (unpair p).2
        let b := (unpair a).2
        let u := (unpair b).2
        have e := h.trip N s (unpair p).1 (unpair a).1 (unpair b).1 (unpair u).1 (unpair u).2
        simp only [u, b, a, pair_unpair] at e
        exact e
      · rw [move_other]
        rfl

def entry (init : Program 1) (d t : Program 3) : Program 3 :=
  let i : Program 3 := .proj 0
  let N : Program 3 := .proj 2
  let parent := leftCode.apply₁ (off i)
  let m := rightCode.apply₁ (off i)
  let state := readTable.apply₃ i (.proj 1) parent
  let base := ifZero.apply₃ N (constNat 3 0) (succ.apply₁ (init.apply₁ N))
  ifZero.apply₃ i base ((advance d t).apply₃ N state m)

def replay (init : Program 1) (d t : Program 3) : Program 2 :=
  paramCourse (entry init d t)

private theorem at_zero (init : Program 1) (d t : Program 3) (N : Nat) :
    (replay init d t).eval (two 0 N) =
      if N = 0 then 0 else init.eval (Fin.cases N Fin.elim0) + 1 := by
  change ifZero.eval (three N 0 (init.eval (Fin.cases N Fin.elim0) + 1)) = _
  rw [eval_ifZero]

private theorem at_node (init : Program 1) (d t : Program 3) (N i m : Nat) :
    (replay init d t).eval (two (node i m) N) =
      (advance d t).eval (three N ((replay init d t).eval (two i N)) m) := by
  unfold replay
  rw [eval_paramCourse]
  conv => lhs; arg 1; unfold entry
  simp only [app₃, app₁, off, eval_ifZero, project, first₃, second₃, last₃,
    show node i m ≠ 0 from node_ne_nil i m, ↓reduceIte, eval_pred,
    show node i m - 1 = pair i m from rfl, eval_leftCode, eval_rightCode,
    unpair_pair, eval_readTable_param (entry init d t) N (left_lt_node i m)]

theorem eval_replay (h : Local enc init d t) (N H : Nat) :
    (replay init d t).eval (two H N) = saved enc (resultAt N H) := by
  induction H using Nat.strongRecOn with
  | ind H ih =>
    cases H with
    | zero =>
      rw [at_zero, result_zero, h.initial]
      split <;> rfl
    | succ H =>
      obtain ⟨i, m, eq⟩ : ∃ i m, H+1 = node i m :=
        ⟨_, _, congrArg Nat.succ (pair_unpair H).symm⟩
      rw [eq] at ih ⊢
      rw [at_node, ih _ (left_lt_node _ _), eval_advance h, result_node]

def legal (init : Program 1) (d t : Program 3) : Program 2 :=
  ifZero.apply₃ ((replay init d t).apply₂ (.proj 1) (.proj 0)) (constNat 2 0) (constNat 2 1)

theorem codesLegal (h : Local enc init d t) : CodesLegal (legal init d t) := by
  intro N H
  rw [legal, app₃, app₂, project, project, first₂, last₂, eval_constNat, eval_constNat,
    eval_ifZero, eval_replay h, ← result_iff]
  cases resultAt N H <;> simp [saved]

end TimeTravelZF.Arithmetic.Program.Replay
