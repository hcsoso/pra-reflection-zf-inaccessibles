import TimeTravelZF.ChoiceProgram

/-! The logical emitter takes exactly the scheduler's three inputs.
Its output is a singleton tape and the next control, including for a
return that transfers execution to a nonlogical instruction. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def opcode : Program 1 :=
  tagP (leftCode.apply₁ (rightCode.apply₁ (tagP (tagP leftCode))))

theorem eval_opcode (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat) :
    opcode.eval (Fin.cases (controlCode address (.proof t Γ w xs pc)) Fin.elim0) =
      tag (instruction t) := by
  have head : (unpair (unpair (tag (address t Γ))).2).1 = instruction t := by
    cases t <;> simp only [address, cell, tag_node, unpair_pair]
  simp only [opcode, controlCode, eval_tagP, app₁, eval_leftCode, eval_rightCode, unpair_pair,
    tag_node, head]

private def selectResult (k terminal pad cut : Nat) :=
  if k = 2 then cut else if k = 1 then pad else if k = 3 then pad
  else if k = 6 then pad else if k = 8 then pad else terminal

private def selectP (k terminal pad cut : Program 3) :=
  let test := fun i => ifOne (equalP k (constNat 3 i))
  test 2 cut (test 1 pad (test 3 pad (test 6 pad (test 8 pad terminal))))

private theorem eval_selectP (k terminal pad cut : Program 3) (ρ : Fin 3 → Nat) :
    (selectP k terminal pad cut).eval ρ =
      selectResult (k.eval ρ) (terminal.eval ρ) (pad.eval ρ) (cut.eval ρ) := by
  simp only [selectP, selectResult, eval_ifOne, eval_equalP, eval_constNat]

def drawOutput (x count next : Program 3) :=
  let m := fixed 0 (pairCode.apply₂ x count)
  pairCode.apply₂ (nodeCode.apply₂ m (constNat 3 0)) next

theorem eval_drawOutput (x count next : Program 3) (ρ : Fin 3 → Nat) :
    (drawOutput x count next).eval ρ = pair (tape [.draw (x.eval ρ) (count.eval ρ)]) (next.eval ρ) := by
  simp only [drawOutput, fixed, app₂, eval_pairCode, eval_nodeCode, eval_constNat]
  rfl

private def logicalWith (op structural : Program 1) (base cut : Program 2)
    (terminal : Program 3) : Program 3 :=
  let z : Program 3 := .proj 2
  let s := pred.apply₁ (leftCode.apply₁ (rightCode.apply₁ z))
  let c := rightCode.apply₁ (rightCode.apply₁ z)
  let x := base.apply₂ s (leftCode.apply₁ z)
  selectP (op.apply₁ c) (terminal.apply₃ (.proj 1) s c)
    (drawOutput x (constNat 3 1) (structural.apply₁ c))
    (drawOutput x (constNat 3 2) (cut.apply₂ s c))

private theorem eval_logicalWith (op structural : Program 1) (base cut : Program 2)
    (terminal : Program 3) (N p s h c : Nat) :
    (logicalWith op structural base cut terminal).eval (three N p (pair h (pair (s+1) c))) =
      let x := base.eval (two s h)
      selectResult (op.eval (Fin.cases c Fin.elim0)) (terminal.eval (three p s c))
        (pair (tape [.draw x 1]) (structural.eval (Fin.cases c Fin.elim0)))
        (pair (tape [.draw x 2]) (cut.eval (two s c))) := by
  simp only [logicalWith, eval_selectP, eval_drawOutput, app₁, app₂, app₃, project,
    second₃, last₃, eval_leftCode, eval_rightCode, unpair_pair, eval_pred, Nat.add_sub_cancel,
    eval_constNat]

def logicalCode := logicalWith opcode structuralControl retainedBase cutControl terminalCode

private theorem structural_select {t : Tree} (ht : Structural t) (a b c : Nat) :
    selectResult (tag (instruction t)) a b c = b := by
  cases t <;> simp [Structural, selectResult, instruction, tag_node] at ht ⊢

private theorem terminal_select {t : Tree} (ht : Terminal t) (a b c : Nat) :
    selectResult (tag (instruction t)) a b c = a := by
  cases t <;> simp [Terminal, selectResult, instruction, tag_node] at ht ⊢

private theorem cut_select (A : F) (l r : Tree) (a b c : Nat) :
    selectResult (tag (instruction (.cut A l r))) a b c = c := by
  simp [selectResult, instruction, tag_node]

private theorem successful {P : List Site} {N pc : Nat} {s : State} {h : List Move} {t : Tree}
    {Γ : Ctx} {w : Frame} {xs : Slots} {u : Output}
    (out : logical P N s h t Γ w xs pc = some u) :
    Terminal t ∨ Structural t ∨ ∃ A l r, t = .cut A l r := by
  cases t <;> simp [Terminal, Structural, logical] at out ⊢

theorem eval_logicalCode {P : List Site} {N pc : Nat} {s : State} {h : List Move} {t : Tree}
    {Γ : Ctx} {w : Frame} {xs : Slots} {u : Output} (ok : run N (seed N) h = some s)
    (out : logical P N s h t Γ w xs pc = some u) :
    logicalCode.eval (three N (rows P) (pack h s (controlCode address (.proof t Γ w xs pc)))) =
      outputCode address u := by
  rw [logicalCode, pack, eval_logicalWith]
  dsimp only
  rw [eval_opcode, eval_retainedBase ok]
  rcases successful out with ht | ht | ⟨A,l,r,rfl⟩
  · rw [terminal_select ht]
    exact (eval_terminalCode ht out).1
  · obtain ⟨hm,_,hc⟩ := eval_structuralControl ht out
    rw [structural_select ht, hc, outputCode, hm]
    rfl
  · obtain ⟨hm,_,hc⟩ := eval_cutControl out
    rw [cut_select, hc, outputCode, hm]

def LogicBlock (z : Config) : Prop :=
  match z.control with
  | .proof t .. => route t = .logic
  | .special .. => False

/-- The logical part of the block specification in TreeSchedule.Executes. -/
theorem logical_block {P : List Site} {N : Nat} {z u : Config} {batch : List Move}
    (ht : LogicBlock z) (ok : StateOK P (Least.tests N) N z)
    (out : block handler P N z = some u) (ext : u.history = z.history ++ batch) :
    logicalCode.eval (three N (rows P) (pack z.history z.board (annotation z))) =
      pair (tape batch) (annotation u) := by
  obtain ⟨h,s,L,c⟩ := z
  cases c with
  | special => contradiction
  | proof t Γ w xs pc =>
    change route t = .logic at ht
    simp only [block, deferred, ht, Bool.false_eq_true, ↓reduceIte, direct] at out
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp out
    change h ++ [o.move] = h ++ batch at ext
    cases List.append_cancel_left ext
    exact eval_logicalCode ok.play ho

end TimeTravelZF.Aux.Replay.Numeric
