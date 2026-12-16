import TimeTravelZF.StructuralProgram

/-! A cut saves its positive entry with the old counter and bindings.
The right subtree starts after the whole positive table. Its evidence
contains a fresh denial followed by the old live inputs. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def saveChoice : Program 3 :=
  let y := add.apply₂ (boardWidth.apply₁ (.proj 0)) (constNat 3 2)
  let t := add.apply₂ y (constNat 3 1)
  let frozen := pairCode.apply₂ (.proj 1) (.proj 2)
  let d := fixed 6 (pairCode.apply₂ y (pairCode.apply₂ t frozen))
  nodeCode.apply₂ d (.proj 2)

theorem eval_saveChoice {N x : Nat} {s u : State} {w : Frame} {xs ys : Slots}
    (h : choose N s x w xs = some (u,ys)) :
    draw N s x 2 = some u ∧
      saveChoice.eval (three s.code (frameCode w) (slotsCode xs)) = slotsCode ys := by
  simp only [choose, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨b,hb,rfl,rfl⟩ := h
  refine ⟨hb,?_⟩
  simp only [saveChoice, fixed, app₁, app₂, project, first₃, second₃, last₃, eval_boardWidth,
    eval_constNat, eval_add, eval_pairCode, eval_nodeCode, slots_cons, denial, saved_code, slots_id]

def branchCode : Program 2 :=
  let z := constNat 2 0
  pairCode.apply₂ z (pairCode.apply₂ (.proj 0) (pairCode.apply₂ z (bindings.apply₁ (.proj 1))))

theorem eval_branchCode (pc : Nat) (w : Frame) (A : F) :
    branchCode.eval (two pc (frameCode w)) = frameCode (branch w pc A) := by
  simp only [branchCode, app₁, app₂, project, first₂, last₂, eval_constNat, eval_pairCode,
    eval_bindings]
  rfl

def cutControl : Program 2 :=
  let c : Program 2 := .proj 1
  let head := leftCode.apply₁ c
  let children := bodyP (tagP head)
  let pc := bodyP head
  let w := leftCode.apply₁ (rightCode.apply₁ c)
  let xs := rightCode.apply₁ (rightCode.apply₁ c)
  let next := skipLeft.apply₂ pc (leftCode.apply₁ children)
  let ys := saveChoice.apply₃ (.proj 0) (branchCode.apply₂ pc w) xs
  pairCode.apply₂ (nodeCode.apply₂ (rightCode.apply₁ children) next) (pairCode.apply₂ w ys)

private theorem cut_cell (s op g l r pc w xs : Nat) :
    cutControl.eval (two s (pair (node (cell 3 op g l r) pc) (pair w xs))) =
      pair (node r (skipLeft.eval (two pc l)))
        (pair w (saveChoice.eval (three s (branchCode.eval (two pc w)) xs))) := by
  simp only [cutControl, eval_tagP, eval_bodyP, app₁, app₂, app₃, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, cell, body_node, tag_node, eval_pairCode,
    eval_nodeCode]

theorem eval_cutControl {P : List Site} {N pc : Nat} {s : State} {moves : List Move}
    {A : F} {l r : Tree} {Γ : Ctx} {w : Frame} {xs : Slots} {u : Output}
    (h : logical P N s moves (.cut A l r) Γ w xs pc = some u) :
    u.move = .draw (retained N (seed N) moves 0) 2 ∧ step N s u.move = some u.state ∧
    cutControl.eval (two s.code (controlCode address (.proof (.cut A l r) Γ w xs pc))) =
      controlCode address u.next := by
  simp only [logical, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨b,ys⟩,choice,rfl⟩ := h
  obtain ⟨hb,hy⟩ := eval_saveChoice choice
  refine ⟨rfl,hb,?_⟩
  simp only [controlCode, address, cut_cell, eval_skipLeft pc w A Γ l, eval_branchCode pc w A, hy]

end TimeTravelZF.Aux.Replay.Numeric
