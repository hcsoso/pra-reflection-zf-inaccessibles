import TimeTravelZF.AddressStrategy
import TimeTravelZF.AssemblyProgram

/-! Both passes and the entire game simulator are now fixed, apart
from the local construction of one proof address from its premises. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Stopping ZF.ScriptStack

def compileWith (combine : Program 2) := normalize (compiler combine)
def strategyWith (combine : Program 2) := movesFor (compileWith combine)
def budgetWith (combine : Program 2) := budgetTree (compileWith combine)

def Assembles (combine : Program 2) : Prop :=
  ∀ p t, compileTree p = some t → Builds (action combine) [⟨p,0,[]⟩] [address t []]

variable {combine : Program 2} {p : Nat} {t : Tree}

theorem eval_compileWith (h : Assembles combine) (read : compileTree p = some t) :
    (compileWith combine).eval (Fin.cases p Fin.elim0) = address (lower t []) [] :=
  normalize_correct (eval_compiler _ _ _ (h p t read))

theorem eval_budgetWith (h : Assembles combine) (read : compileTree p = some t) :
    (budgetWith combine).eval (Fin.cases p Fin.elim0) = budget p := by
  rw [budgetWith, eval_budgetTree (eval_compileWith h read), budget, compiled, read]
  rfl

theorem script_moves (h : Assembles combine) (read : compileTree p = some t)
    (N : Nat) (bound : budget p ≤ N) (i : Nat) :
    (strategyWith combine).eval (three N p i) = (strategy N p i).code := by
  have code : compiled p = some (lower t []) := by rw [compiled, read]; rfl
  rw [budget, code] at bound
  exact eval_schedule ((compileTree_exact p).mpr ⟨t,read,compileTree_checked read⟩)
    code bound (local_tree (eval_compileWith h read) (executes _ _)) i

theorem script_prefix (h : Assembles combine)
    (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let n := (budgetWith combine).eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode (strategyWith combine)).eval
      (three i n p))) = 1 := by
  obtain ⟨t,read,_⟩ := (compileTree_exact p).mp ok
  exact source_prefix ok read (eval_compiler _ _ _ (h p t read)) (executes _ _) i

end TimeTravelZF.Aux.Replay.Numeric.Source
