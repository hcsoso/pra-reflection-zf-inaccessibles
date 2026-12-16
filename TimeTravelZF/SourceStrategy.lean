import TimeTravelZF.ImageUniqueness

/-! A single primitive recursive strategy now takes the source script
number as its parameter. No proof tree, proof address or schema oracle
is an additional input. The evaluation theorems here are over Nat. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Prefixes Family

def allOutputs : Plan 2 4 fourthCtx :=
  inputStep (lookup (hitStep (functionalStep coincide)))

def replacementBase := (replaceBase (filterStep (compareStep allOutputs))).p

theorem replacement_base_ok : Schema.AtBase 2 ZF.replacementTemplate replacementBase :=
  replaceBase_ok _

def replacementProof := Schema.family replacementCode replacementBase

theorem replacement_ok : SchemaOK .replacement replacementProof :=
  Schema.rep_ok replacement_base_ok

def sourceBuilder := builder substitution separationProof replacementProof
def sourceMoves := strategyWith sourceBuilder
def sourceBudget := budgetWith sourceBuilder

theorem source_checked {p : Nat} (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    ∃ t : Tree, t.check 0 0 [] = true ∧
      (compileWith sourceBuilder).eval (Fin.cases p Fin.elim0) = address (lower t []) [] := by
  obtain ⟨t,ht,h⟩ := compile_checked replace_ok separation_ok replacement_ok ok
  exact ⟨t,ht,normalize_correct h⟩

theorem source_prefix {p : Nat} (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) (i : Nat) :
    let n := sourceBudget.eval (Fin.cases p Fin.elim0)
    boardMoves.legal.eval (two n ((history .nodeCode sourceMoves).eval (three i n p))) = 1 :=
  compiler_prefix replace_ok separation_ok replacement_ok ok i

theorem source_positive {p : Nat} (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    0 < sourceBudget.eval (Fin.cases p Fin.elim0) := by
  obtain ⟨t,ht,h⟩ := source_checked ok
  rw [sourceBudget, budgetWith, eval_budgetTree h]
  exact (checked_initial ht (Nat.le_refl _)).1

theorem consistency_of_source_stop
    (stops : (stop (onHistories boardMoves.legal) sourceMoves).Holds Fin.elim0) :
    conZF.Holds Fin.elim0 := by
  rw [conZF_iff]
  rintro ⟨proof,accepted⟩
  have ok := (Program.eval_refuteZF_iff proof.code).mpr ⟨proof,rfl,accepted⟩
  let n := sourceBudget.eval (Fin.cases proof.code Fin.elim0)
  obtain ⟨i,bad⟩ := (stop_correct _).mp stops proof.code (n-1)
  rw [Nat.sub_add_cancel (source_positive ok)] at bad
  have yes := source_prefix ok i
  dsimp only at yes
  rw [legal_correct] at yes
  exact bad yes

end TimeTravelZF.Aux.Replay.Numeric.Source
