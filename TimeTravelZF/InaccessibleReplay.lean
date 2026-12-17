import TimeTravelZF.InaccessibleResult
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

def Dot.code (d : Dot) :=
  pair d.level (pair (boolCode d.roof) (pair d.tick (pair d.credit (listCode id d.hist))))

def Board.code (b : Board) :=
  pair (listCode Dot.code b.dots) (pair (Game.graphCode b.graph)
    (pair (listCode edgeCode b.marks) (pair b.counter (optionNatCode b.pointer))))

def State.code (s : State) := pair (listCode Board.code s.pages) s.now.code

def saved : Option State → Nat
  | none => 0
  | some s => s.code+1

namespace Machine

/-- The head of the tape is the latest move. The list fold supplies
the result for the earlier history as its second input. -/
def base (init : Program 1) : Program 1 :=
  ifZero.apply₃ (.proj 0) (constNat 1 0) (Program.succ.apply₁ init)

def replay (init : Program 1) (advance : Program 3) : Program 2 :=
  Lists.fold (base init) advance

def test (init : Program 1) (advance : Program 3) : Program 2 :=
  ifZero.apply₃ ((replay init advance).apply₂ (.proj 1) (.proj 0)) (constNat 2 0) (constNat 2 1)

structure Correct (n : Nat) (init : Program 1) (advance : Program 3) : Prop where
  start : ∀ N, init.eval (Fin.cases N Fin.elim0) = (seed n N).code
  step : ∀ m s N, advance.eval (three m (saved s) N) = saved (resume n N s m)

variable {n : Nat} {init : Program 1} {advance : Program 3}

theorem Correct.replayOK (h : Correct n init advance) (N H : Nat) :
    (replay init advance).eval (two H N) = saved (result n N H) := by
  unfold replay
  induction H using Nat.strongRecOn with
  | ind H ih =>
    cases H with
    | zero =>
      rw [Lists.fold_nil,result_zero]
      change ifZero.eval (three N 0 (init.eval (Fin.cases N Fin.elim0)+1)) = _
      rw [eval_ifZero,h.start]
      split <;> rfl
    | succ H =>
      obtain ⟨m,t,e⟩ : ∃ m t, H+1 = node m t :=
        ⟨_,_,congrArg Nat.succ (pair_unpair H).symm⟩
      rw [e] at ih ⊢
      rw [Lists.fold_cons,ih _ (right_lt_node _ _),h.step,result_node]

theorem Correct.legalOK (h : Correct n init advance) (N H : Nat) :
    (test init advance).eval (two N H) = 1 ↔ legalCode n N H = true := by
  rw [test,app₃,app₂,project,project,first₂,last₂,eval_constNat,eval_constNat,eval_ifZero,
    h.replayOK,← result_iff]
  cases result n N H <;> simp [saved]

end Machine
end TimeTravelZF.Inaccessible
