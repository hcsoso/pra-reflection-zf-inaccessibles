import TimeTravelZF.RowProgram

/-! The scheduler carries no separate route flag. A special return
has zero in the address field. Otherwise the instruction tag determines
which program must emit the next block. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def activeRoute : Control → Route
  | .proof t .. => route t
  | .special .. => .other

private def pick (k logic graph arith row extra : Nat) :=
  if k < 10 then logic else if k < 17 then graph else if k < 22 then extra
  else if k < 23 then row else if k < 24 then extra else if k < 26 then row
  else if k < 27 then extra else arith

private def result (r : Route) (logic graph arith row extra : Nat) :=
  match r with
  | .logic => logic
  | .graph => graph
  | .numeric => arith
  | .row => row
  | .other => extra

private theorem pick_instruction (t : Tree) (a b c d e : Nat) :
    pick (tag (instruction t)) a b c d e = result (route t) a b c d e := by
  cases t <;> simp [pick, instruction, tag_node, result, route]

private def dispatchWith (logic graph arith row extra : Program 3) : Program 3 :=
  let c := rightCode.apply₁ (rightCode.apply₁ (.proj 2 : Program 3))
  let k := opcode.apply₁ c
  let test := fun i => ifLt k (constNat 3 i)
  ifZero.apply₃ (leftCode.apply₁ c) extra
    (test 10 logic (test 17 graph (test 22 extra (test 23 row (test 24 extra
      (test 26 row (test 27 extra arith)))))))

def inputs (N : Nat) (P : List Site) (z : Config) :=
  three N (rows P) (pack z.history z.board (annotation z))

private theorem dispatch_eq (logic graph arith row extra : Program 3)
    (N : Nat) (P : List Site) (z : Config) :
    let ρ := inputs N P z
    (dispatchWith logic graph arith row extra).eval ρ =
      result (activeRoute z.control) (logic.eval ρ) (graph.eval ρ)
        (arith.eval ρ) (row.eval ρ) (extra.eval ρ) := by
  have eq (ρ : Fin 3 → Nat) :
      (dispatchWith logic graph arith row extra).eval ρ =
        let c := (unpair (unpair (ρ 2)).2).2
        if (unpair c).1 = 0 then extra.eval ρ
        else pick (opcode.eval (Fin.cases c Fin.elim0)) (logic.eval ρ)
          (graph.eval ρ) (arith.eval ρ) (row.eval ρ) (extra.eval ρ) := by
    simp only [dispatchWith, app₃, eval_ifZero, eval_ifLt, app₁, project,
      eval_leftCode, eval_rightCode, eval_constNat, pick]
  dsimp only
  rw [eq]
  have ctl : (unpair (unpair (inputs N P z 2)).2).2 = controlCode address z.control := by
    simp only [inputs, last₃, pack, unpair_pair, annotation]
  rw [ctl]
  dsimp only
  cases z.control with
  | special w xs => simp only [controlCode, unpair_pair, ↓reduceIte, activeRoute, result]
  | proof t Γ w xs pc =>
    rw [eval_opcode, pick_instruction, activeRoute]
    simp only [controlCode, unpair_pair, show node (address t Γ) pc ≠ 0 from node_ne_nil _ _,
      ↓reduceIte]

def directCode (extra : Program 3) : Program 3 :=
  dispatchWith logicalCode (leafCode graphArgs) (leafCode arithmeticArgs) (leafCode rowArgs) extra

theorem eval_directCode (extra : Program 3) {P : List Site} {N : Nat}
    {z u : Config} {batch : List Move} (ok : StateOK P (Least.tests N) N z)
    (out : block handler P N z = some u) (ext : u.history = z.history ++ batch) :
    (directCode extra).eval (inputs N P z) =
      if deferred z.control then extra.eval (inputs N P z) else pair (tape batch) (annotation u) := by
  have flag : deferred z.control =
      (match activeRoute z.control with | .other => true | _ => false) := by
    cases z.control with
    | special => rfl
    | proof t Γ w xs pc => simp only [activeRoute, deferred]; cases route t <;> rfl
  have classify (r : Route) (hr : activeRoute z.control = r) (ne : r ≠ .other) :
      OnRoute r z := by
    unfold OnRoute
    cases h : z.control with
    | proof => rw [h] at hr; exact hr
    | special => rw [h] at hr; exact (ne hr.symm).elim
  rw [directCode, dispatch_eq, flag]
  cases hr : activeRoute z.control <;> simp only [result, Bool.false_eq_true, ↓reduceIte]
  case logic =>
    have hl : LogicBlock z := by
      have a := classify _ hr (by intro h; cases h)
      unfold OnRoute at a
      unfold LogicBlock
      exact a
    exact logical_block hl ok out ext
  case graph => exact graph_block (classify _ hr (by intro h; cases h)) out ext
  case numeric => exact arithmetic_block (classify _ hr (by intro h; cases h)) out ext
  case row => exact row_block (classify _ hr (by intro h; cases h)) out ext

/-- In particular, a direct block is independent of every deferred implementation. -/
theorem direct_block (extra : Program 3) {P : List Site} {N : Nat}
    {z u : Config} {batch : List Move} (ok : StateOK P (Least.tests N) N z)
    (ordinary : deferred z.control = false)
    (out : block handler P N z = some u) (ext : u.history = z.history ++ batch) :
    (directCode extra).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  rw [eval_directCode extra ok out ext, ordinary]
  rfl

def DeferredExecutes (extra : Program 3) (N : Nat) (t : Tree) : Prop :=
  ∀ z u batch, StateOK (cutTable t) (Least.tests N) N z → deferred z.control = true →
    handler (cutTable t) N z = some u → u.history = z.history ++ batch →
    extra.eval (inputs N (cutTable t) z) = pair (tape batch) (annotation u)

theorem executes_of_deferred {extra : Program 3} {N : Nat} {t : Tree}
    (e : DeferredExecutes extra N t) : Executes (directCode extra) N t := by
  intro z u batch ok out ext
  refine (eval_directCode extra ok out ext).trans ?_
  split
  · next hd =>
      apply e z u batch ok hd _ ext
      simpa only [block, hd, ↓reduceIte] using out
  · rfl

theorem direct_prefix {source : Program 1} {extra : Program 3} {p : Nat} {t : Tree}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1)
    (code : compileTree p = some t)
    (h : source.eval (Fin.cases p Fin.elim0) = address t [])
    (e : DeferredExecutes extra (cutBudget (lower t [])) (lower t [])) (i : Nat) :
    let compiler := normalize source
    let n := (budgetTree compiler).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode
      (schedule (bootTree compiler) (emitTree compiler (directCode extra)))).eval (three i n p))) = 1 :=
  source_prefix ok code h (executes_of_deferred e) i

end TimeTravelZF.Aux.Replay.Numeric
