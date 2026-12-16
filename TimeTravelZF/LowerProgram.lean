import TimeTravelZF.LowerInstruction
import TimeTravelZF.TreeSchedule

/-! Traverse a source address from its premises up. The output is exactly
the address of the lowered tree, including contexts on newly inserted
cuts, weakenings and terminal clashes. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game
open Lowering

private def lowerStep : Program 2 :=
  let i : Program 2 := .proj 0
  let hd := tagP i
  let metaData := rightCode.apply₁ hd
  let get := fun x => readTable.apply₃ i (.proj 1) x
  rebuildP (leftCode.apply₁ hd) (leftCode.apply₁ metaData) (rightCode.apply₁ metaData)
    (get (leftCode.apply₁ (bodyP i))) (get (rightCode.apply₁ (bodyP i)))

def lowerCode := course lowerStep

private theorem eval_lowerStep (shape op g l r tab : Nat) :
    lowerStep.eval (two (cell shape op g l r) tab) =
      rebuild shape op g (readTable.eval (three (cell shape op g l r) tab l))
        (readTable.eval (three (cell shape op g l r) tab r)) := by
  simp only [lowerStep, eval_rebuildP, app₁, app₃, project, first₂, last₂, eval_tagP,
    eval_bodyP, cell, tag_node, body_node, eval_leftCode, eval_rightCode, unpair_pair]

private theorem lower_cell (shape op g l r : Nat) :
    lowerCode.eval (Fin.cases (cell shape op g l r) Fin.elim0) =
      rebuild shape op g (lowerCode.eval (Fin.cases l Fin.elim0))
        (lowerCode.eval (Fin.cases r Fin.elim0)) := by
  have hp : pair l r < cell shape op g l r := right_lt_node _ _
  have hl := Nat.lt_of_le_of_lt (left_le_pair l r) hp
  have hr := Nat.lt_of_le_of_lt (right_le_pair l r) hp
  unfold lowerCode
  rw [eval_course, eval_lowerStep, eval_readTable lowerStep hl, eval_readTable lowerStep hr]

private theorem lower_leaf (op g : Nat) :
    lowerCode.eval (Fin.cases (cell 0 op g 0 0) Fin.elim0) = cell 0 op g 0 0 := by
  rw [lower_cell]
  simp [rebuild]

private theorem lower_one (op g l : Nat) :
    lowerCode.eval (Fin.cases (cell 1 op g l 0) Fin.elim0) =
      unaryAt op g (lowerCode.eval (Fin.cases l Fin.elim0)) := by
  rw [lower_cell]
  simp only [rebuild, Nat.lt_irrefl, ↓reduceIte, show 1 < 2 by decide]

private theorem lower_two (op g l r : Nat) :
    lowerCode.eval (Fin.cases (cell 2 op g l r) Fin.elim0) =
      splitAt op g (lowerCode.eval (Fin.cases l Fin.elim0))
        (lowerCode.eval (Fin.cases r Fin.elim0)) := by
  rw [lower_cell]
  simp [rebuild]

private theorem lower_cut (op g l r : Nat) :
    lowerCode.eval (Fin.cases (cell 3 op g l r) Fin.elim0) =
      cell 3 op g (lowerCode.eval (Fin.cases l Fin.elim0))
        (lowerCode.eval (Fin.cases r Fin.elim0)) := by
  rw [lower_cell]
  simp [rebuild]

theorem eval_lowerCode (t : Tree) (Γ : Ctx) :
    lowerCode.eval (Fin.cases (address t Γ) Fin.elim0) = address (lower t Γ) Γ := by
  induction t generalizing Γ <;> simp only [lower, address]
  case cut A l r ih jh => rw [lower_cut, ih, jh]; rfl
  case split A B l r ih jh =>
    rw [lower_two, ih, jh]
    simp only [instruction, splitAt, cutAt, clashAt, body_node, unpair_pair, listCode_cons,
      formulaCode]
  case doubleNeg A l ih =>
    rw [lower_one, ih]
    simp [instruction, unaryAt, tag_node, body_node, cutAt, clashAt, formulaCode]
  case instanceAt A i l ih =>
    rw [lower_one, ih]
    simp [instruction, unaryAt, tag_node, body_node, instanceAtCode, context_address,
      cutAt, clashAt, formulaCode]
  case instanceN A i l ih =>
    rw [lower_one, ih]
    simp [instruction, unaryAt, tag_node, body_node, instanceAtCode, context_address,
      cutAt, clashAt, formulaCode]
  case keep | unpack | witness | witnessN =>
    rename_i ih
    rw [lower_one, ih]
    simp [instruction, unaryAt, tag_node]
  all_goals exact lower_leaf _ _

/-- The source compiler now only needs to supply the original derivation
with its premise contexts. The same program handles every proof number. -/
def normalize (source : Program 1) := lowerCode.apply₁ source

theorem normalize_correct {source : Program 1} {p : Nat} {t : Tree}
    (h : source.eval (Fin.cases p Fin.elim0) = address t []) :
    (normalize source).eval (Fin.cases p Fin.elim0) = address (lower t []) [] := by
  rw [normalize, app₁, h, eval_lowerCode]

theorem source_prefix {source : Program 1} {exec : Program 3} {p : Nat} {t : Tree}
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1)
    (code : compileTree p = some t)
    (h : source.eval (Fin.cases p Fin.elim0) = address t [])
    (e : Executes exec (cutBudget (lower t [])) (lower t [])) (i : Nat) :
    let compiler := normalize source
    let n := (budgetTree compiler).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode
      (schedule (bootTree compiler) (emitTree compiler exec))).eval (three i n p))) = 1 := by
  have c : compiled p = some (lower t []) := by rw [compiled, code]; rfl
  exact tree_prefix ok c (normalize_correct h) e i

end TimeTravelZF.Aux.Replay.Numeric
