import TimeTravelZF.FrameProgram
import TimeTravelZF.LowerProgram

/-! Each terminal logical instruction builds a denial and its argument
from the active control alone. The shared call program then runs the trip
and selects the saved continuation. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def Terminal : Tree → Prop
  | .clash .. | .split .. | .instanceAt .. | .instanceN .. => True
  | _ => False

private def arguments (op g l w xs : Nat) :=
  let read := fun a => readSlot.eval (three g xs a)
  let deny := fun a => read (node 8 a)
  let p := body op
  let a := (unpair p).1
  let b := (unpair p).2
  let v := read (body (tag (context l)))
  if tag op < 1 then pair (deny p) (read p)
  else if tag op < 5 then pair (deny (node 9 p)) (node 2 (pair (read a) (read b)))
  else if tag op < 8 then pair (deny (node 10 a)) (node 3 (pair (objectAt.eval (two w b)) v))
  else pair (deny (node 11 a)) (node 4 (pair (numberAt.eval (two w b)) v))

def terminalArgs : Program 1 :=
  let i := tagP leftCode
  let metadata := rightCode.apply₁ (tagP i)
  let op := leftCode.apply₁ metadata
  let g := rightCode.apply₁ metadata
  let l := leftCode.apply₁ (bodyP i)
  let w := leftCode.apply₁ rightCode
  let xs := rightCode.apply₁ rightCode
  let read := fun a => readSlot.apply₃ g xs a
  let deny := fun a => read (fixed 8 a)
  let p := bodyP op
  let a := leftCode.apply₁ p
  let b := rightCode.apply₁ p
  let ctx := rightCode.apply₁ (rightCode.apply₁ (tagP l))
  let v := read (bodyP (tagP ctx))
  let mk := fun x y : Program 1 => pairCode.apply₂ x y
  let test := fun k => ifLt (tagP op) (constNat 1 k)
  test 1 (mk (deny p) (read p))
    (test 5 (mk (deny (fixed 9 p)) (fixed 2 (mk (read a) (read b))))
      (test 8 (mk (deny (fixed 10 a)) (fixed 3 (mk (objectAt.apply₂ w b) v)))
        (mk (deny (fixed 11 a)) (fixed 4 (mk (numberAt.apply₂ w b) v)))))

private theorem args_cell (shape op g l r pc w xs : Nat) :
    terminalArgs.eval (Fin.cases (pair (node (cell shape op g l r) pc) (pair w xs)) Fin.elim0) =
      arguments op g l w xs := by
  simp only [terminalArgs, arguments, context, eval_ifLt, eval_tagP, eval_bodyP, fixed,
    app₁, app₂, app₃, eval_constNat, eval_leftCode, eval_rightCode, unpair_pair, cell,
    body_node, tag_node, eval_nodeCode, eval_pairCode]

def terminalCode : Program 3 :=
  invoke.apply₃ (.proj 0) (.proj 1) (terminalArgs.apply₁ (.proj 2))

variable {P : List Site} {N pc : Nat} {s : State} {moves : List Move} {t : Tree}
  {Γ : Ctx} {w : Frame} {xs : Slots} {u : Output}

private theorem args_correct (ht : Terminal t)
    (h : logical P N s moves t Γ w xs pc = some u) :
    ∃ d a, terminalArgs.eval (Fin.cases (controlCode address (.proof t Γ w xs pc)) Fin.elim0) =
      pair (evidenceCode d) (evidenceCode a) ∧
      (call N s d a).bind (dispatch P) = some u := by
  cases t <;> simp only [Terminal] at ht <;> try contradiction
  case clash A =>
    simp only [logical, clash, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c,⟨a,ha,d,hd,hc⟩,hu⟩ := h
    refine ⟨d.2,a.2,?_,Option.bind_eq_some_iff.mpr ⟨c,hc,hu⟩⟩
    simp only [controlCode, address, args_cell]
    have dn := eval_readSlot hd
    rw [formulaCode] at dn
    simp [instruction, arguments, body_node, tag_node, eval_readSlot ha, dn]
  case split A B l r =>
    simp only [logical, pairCall, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c,⟨a,ha,b,hb,d,hd,hc⟩,hu⟩ := h
    refine ⟨d.2,.pair a.2 b.2,?_,Option.bind_eq_some_iff.mpr ⟨c,hc,hu⟩⟩
    simp only [controlCode, address, args_cell]
    have dn := eval_readSlot hd
    simp only [formulaCode] at dn
    simp [instruction, arguments, body_node, tag_node, eval_readSlot ha, eval_readSlot hb,
      dn, evidenceCode]
  case instanceAt A i l =>
    simp only [logical, objCall, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c,⟨a,ha,d,hd,hc⟩,hu⟩ := h
    refine ⟨d.2,.witness (w.rep i) a.2,?_,Option.bind_eq_some_iff.mpr ⟨c,hc,hu⟩⟩
    simp only [controlCode, address, args_cell]
    have dn := eval_readSlot hd
    simp only [formulaCode] at dn
    simp [instruction, arguments, body_node, tag_node, context_address, formulaCode,
      eval_objectAt, eval_readSlot ha, dn, evidenceCode]
  case instanceN A n l =>
    simp only [logical, numCall, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c,⟨a,ha,d,hd,hc⟩,hu⟩ := h
    refine ⟨d.2,.number (n.eval w.nums) a.2,?_,Option.bind_eq_some_iff.mpr ⟨c,hc,hu⟩⟩
    simp only [controlCode, address, args_cell]
    have dn := eval_readSlot hd
    simp only [formulaCode] at dn
    simp [instruction, arguments, body_node, tag_node, context_address, formulaCode,
      eval_numberAt, eval_readSlot ha, dn, evidenceCode]

theorem eval_terminalCode (ht : Terminal t)
    (h : logical P N s moves t Γ w xs pc = some u) :
    let z := terminalCode.eval (three (rows P) s.code (controlCode address (.proof t Γ w xs pc)))
    z = outputCode address u ∧
    runBlock.eval (three N (s.code+1) (unpair z).1) = u.state.code+1 := by
  obtain ⟨d,a,hargs,hcall⟩ := args_correct ht h
  have comp (a : Program 1) (f : Program 3) (x y z : Nat) :
      (f.apply₃ (.proj 0) (.proj 1) (a.apply₁ (.proj 2))).eval (three x y z) =
        f.eval (three x y (a.eval (Fin.cases z Fin.elim0))) := rfl
  dsimp only
  rw [terminalCode, comp, hargs]
  exact eval_invoke address hcall

end TimeTravelZF.Aux.Replay.Numeric
