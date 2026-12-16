import TimeTravelZF.SiteProgram
import TimeTravelZF.ScheduleReduction

/-! Separate production of the lowered tree address from execution.
The dispatcher can now take the table computed from that address. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game

def annotation (z : Config) := controlCode address z.control

def bootTree (compiler : Program 1) : Program 2 :=
  let z := constNat 2 0
  let mk := fun a b : Program 2 => pairCode.apply₂ a b
  let empty := mk z (mk z (mk z (mk z z)))
  mk (nodeCode.apply₂ (compiler.apply₁ (.proj 1)) z) (mk empty z)

def emitTree (compiler : Program 1) (exec : Program 3) : Program 3 :=
  exec.apply₃ (.proj 0) (tableCode.apply₁ (compiler.apply₁ (.proj 1))) (.proj 2)

def budgetTree (compiler : Program 1) : Program 1 := treeBudget.apply₁ compiler

variable {p N : Nat} {t : Tree} {compiler : Program 1} {exec : Program 3}

theorem eval_bootTree (h : compiler.eval (Fin.cases p Fin.elim0) = address t []) (N : Nat) :
    (bootTree compiler).eval (two N p) = annotation (initialConfig N t) := by
  simp only [bootTree, app₁, app₂, project, last₂, h, eval_constNat, eval_nodeCode, eval_pairCode]
  rfl

theorem eval_budgetTree (h : compiler.eval (Fin.cases p Fin.elim0) = address t []) :
    (budgetTree compiler).eval (Fin.cases p Fin.elim0) = cutBudget t :=
  by rw [budgetTree, app₁, h, eval_treeBudget]

theorem eval_emitTree (h : compiler.eval (Fin.cases p Fin.elim0) = address t [])
    (exec : Program 3) (N z : Nat) :
    (emitTree compiler exec).eval (three N p z) =
      exec.eval (three N (rows (cutTable t)) z) := by
  simp only [emitTree, app₃, app₁, project, first₃, second₃, last₃, h,
    eval_tableCode t [] 0 0, cutTable]

def Executes (exec : Program 3) (N : Nat) (t : Tree) : Prop :=
  ∀ z u batch, StateOK (cutTable t) (Least.tests N) N z →
    block handler (cutTable t) N z = some u → u.history = z.history ++ batch →
    exec.eval (three N (rows (cutTable t)) (pack z.history z.board (annotation z))) =
      pair (tape batch) (annotation u)

theorem local_tree (h : compiler.eval (Fin.cases p Fin.elim0) = address t [])
    (e : Executes exec N t) :
    Local (bootTree compiler) (emitTree compiler exec) annotation N p t := by
  refine ⟨eval_bootTree h N, ?_⟩
  intro z u batch ok step extension
  rw [eval_emitTree h]
  exact e z u batch ok step extension

theorem tree_prefix (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1)
    (code : compiled p = some t)
    (h : compiler.eval (Fin.cases p Fin.elim0) = address t [])
    (e : Executes exec (cutBudget t) t) (i : Nat) :
    let n := (budgetTree compiler).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode
      (schedule (bootTree compiler) (emitTree compiler exec))).eval (three i n p))) = 1 := by
  dsimp only
  rw [eval_budgetTree h]
  exact scheduled_prefix ok code (Nat.le_refl _) (local_tree h e) i

end TimeTravelZF.Aux.Replay.Numeric
