import TimeTravelZF.FullDispatch
import TimeTravelZF.LowerProgram

/-! A single primitive recursive strategy with a numerical parameter
for an unlowered proof address. The standard-model consequence uses
the existence of this parameter. Constructing it from the script number
inside PRA is a separate requirement. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Prefixes

def movesFor (compiler : Program 1) : Program 3 :=
  schedule (bootTree compiler) (emitTree compiler execute)

def addressMoves := movesFor lowerCode
def addressBudget := budgetTree lowerCode

theorem checked_initial {t : Tree} (ht : t.check 0 0 [] = true) {N : Nat}
    (budget : cutBudget (lower t []) ≤ N) :
    let d := lower t []
    0 < N ∧ ProgramOK (cutTable d) N ∧ StateOK (cutTable d) (Least.tests N) N (initialConfig N d) := by
  let d := lower t []
  have checked : d.check 0 0 [] = true := lower_checked ht (by simp [Scoped])
  have shape : Normal d [] := lower_normal t []
  obtain ⟨room,limit⟩ := Nat.max_le.mp budget
  refine ⟨by omega,⟨sites_ordered d checked,normal_sites shape 0 0,limit⟩,
    rfl,Nat.le_refl 2,shape,checked,⟨[],[],rfl,?_⟩,room,rfl,?_,rfl,?_⟩
  · simp [emptyFrame,cutTable]
  · simp [FitsFrame,emptyFrame]
  · simp [Holds]

private theorem read_stage (boot : Program 2) (emit : Program 3) (N p i : Nat) :
    (schedule boot emit).eval (three N p i) =
      readMove.eval (two (unpair ((stagesCode boot emit).eval (three (i+1) N p))).1 i) := by
  have pick (r : Program 2) (f : Program 3) :
      (r.apply₂ (leftCode.apply₁ (f.apply₃ (succ.apply₁ (.proj 2)) (.proj 0) (.proj 1)))
        (.proj 2)).eval (three N p i) =
      r.eval (two (unpair (f.eval (three (i+1) N p))).1 i) := by
    simp only [app₂,app₁,app₃,project,first₃,second₃,last₃,eval_leftCode]
    rfl
  exact pick _ _

variable {t : Tree} {N p : Nat} {compiler : Program 1}

theorem eval_movesFor (ht : t.check 0 0 [] = true)
    (h : compiler.eval (Fin.cases p Fin.elim0) = address (lower t []) [])
    (bound : cutBudget (lower t []) ≤ N) (i : Nat) :
    (movesFor compiler).eval (three N p i) = (proposed handler (lower t []) N i).code := by
  obtain ⟨_,prog,start⟩ := checked_initial ht bound
  have eq := eval_stages prog start (local_tree h (executes N _)) (i+1)
  have len := (stages prog start (replay_progress prog) (i+1)).2.1
  dsimp only at eq
  rw [movesFor, read_stage, eq, pack, unpair_pair, eval_readMove _ _ len]
  simp only [proposed, List.getElem?_eq_getElem len, Option.getD_some]

theorem checked_prefix (ht : t.check 0 0 [] = true)
    (h : compiler.eval (Fin.cases p Fin.elim0) = address (lower t []) [])
    (bound : cutBudget (lower t []) ≤ N) (i : Nat) :
    legalCode N ((history .nodeCode (movesFor compiler)).eval (three i N p)) = true := by
  obtain ⟨positive,prog,start⟩ := checked_initial ht bound
  rw [eval_history _ N p _ (eval_movesFor ht h bound), legalCode_code]
  obtain ⟨good,_,eq⟩ := stages prog start (replay_progress prog) i
  rw [eq]
  apply closed _ _ ((iterate handler (lower t []) N i).history.drop i)
  rw [List.take_append_drop]
  exact ⟨positive,_,good.play⟩

theorem address_prefix (ht : t.check 0 0 [] = true) (i : Nat) :
    let a := address t []
    let n := addressBudget.eval (Fin.cases a Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode addressMoves).eval (three i n a))) = 1 := by
  dsimp only
  rw [addressBudget, eval_budgetTree (eval_lowerCode t []), legal_correct]
  exact checked_prefix ht (eval_lowerCode t []) (Nat.le_refl _) i

theorem no_checked_tree
    (stops : (stop (onHistories boardMoves.legal) addressMoves).Holds Fin.elim0) (t : Tree) :
    t.check 0 0 [] ≠ true := by
  intro ht
  let n := cutBudget (lower t [])
  have pos : 0 < n := (checked_initial ht (Nat.le_refl _)).1
  obtain ⟨i,bad⟩ := (stop_correct _).mp stops (address t []) (n-1)
  rw [Nat.sub_add_cancel pos] at bad
  exact bad (checked_prefix ht (eval_lowerCode t []) (Nat.le_refl _) i)

theorem consistency_of_address_stop
    (stops : (stop (onHistories boardMoves.legal) addressMoves).Holds Fin.elim0) :
    conZF.Holds Fin.elim0 := by
  rw [conZF_iff]
  rintro ⟨proof,accepted⟩
  have ok := (Program.eval_refuteZF_iff proof.code).mpr ⟨proof,rfl,accepted⟩
  obtain ⟨d,_,checked⟩ := (compileTree_exact proof.code).mp ok
  exact no_checked_tree stops d checked

end TimeTravelZF.Aux.Replay.Numeric
