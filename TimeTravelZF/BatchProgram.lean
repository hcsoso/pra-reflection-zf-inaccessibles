import TimeTravelZF.ConcreteReplay
import TimeTravelZF.ListPrograms

/-! A block emits its newest move first. The tail of the emitted list
can therefore be executed before its head by primitive recursion. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Program.Batch
open Game Coding Stopping

private theorem snocInduction {motive : List Move → Prop} (h : List Move)
    (nil : motive []) (append_singleton : ∀ t m, motive t → motive (t ++ [m])) : motive h := by
  suffices ∀ xs : List Move, motive xs.reverse by simpa using this h.reverse
  intro xs
  induction xs with
  | nil => exact nil
  | cons m xs ih => rw [List.reverse_cons]; exact append_singleton _ m ih

def tape (h : List Move) := listCode Move.code h.reverse

theorem tape_snoc (h : List Move) (m : Move) :
    tape (h ++ [m]) = node m.code (tape h) := by simp [tape]

def historyOf : Program 1 :=
  (Lists.fold (.zero 1) (nodeCode.apply₂ (.proj 1) (.proj 0))).apply₂ (.proj 0) (.zero 1)

theorem eval_historyOf (h : List Move) :
    historyOf.eval (Fin.cases (tape h) Fin.elim0) = historyCode h := by
  induction h using snocInduction with
  | nil => rfl
  | append_singleton h m ih =>
    rw [tape_snoc,historyCode_snoc]
    unfold historyOf at *
    rw [app₂,project,Fin.cases_zero,Lists.fold_cons,app₂,project,project,first₃,second₃,
      eval_nodeCode]
    exact congrArg (fun i => node i m.code) ih

def combine : Program 3 :=
  (Replay.advance boardMoves.d boardMoves.t).apply₃ (leftCode.apply₁ (.proj 2)) (.proj 1) (.proj 0)

def runBlock : Program 3 :=
  (Lists.fold rightCode combine).apply₂ (.proj 2)
    (pairCode.apply₂ (.proj 0) (.proj 1))

theorem local_ok : Replay.Local State.code seedCode boardMoves.d boardMoves.t :=
  ⟨eval_seedCode,boardMoves.draws,boardMoves.trips⟩

theorem eval_runBlock (N : Nat) (s : State) (h : List Move) :
    runBlock.eval (three N (s.code+1) (tape h)) = Replay.saved State.code (run N s h) := by
  have aux : (Lists.fold rightCode combine).eval (two (tape h) (pair N (s.code+1))) =
      Replay.saved State.code (run N s h) := by
    induction h using snocInduction with
    | nil =>
      rw [show tape [] = 0 from rfl,Lists.fold_nil,eval_rightCode,unpair_pair]
      rfl
    | append_singleton h m ih =>
      rw [tape_snoc,Lists.fold_cons,ih,combine,app₃,app₁,project,project,project,
        first₃,second₃,last₃,eval_leftCode,unpair_pair,Replay.eval_advance local_ok,run_append]
      simp only [resume,Move.decode_code,Option.bind_some,run]
      cases run N s h <;> simp
  rw [runBlock,app₂,app₂,project,project,project,first₃,second₃,last₃,eval_pairCode]
  exact aux

def extend : Program 2 := Lists.append.apply₂ (.proj 1) (.proj 0)

theorem eval_extend (h b : List Move) : extend.eval (two (tape h) (tape b)) = tape (h ++ b) := by
  rw [extend,app₂,project,project,first₂,last₂,tape,tape,tape,List.reverse_append,Lists.eval_append]

/-- Index from the beginning of the play. The out-of-range branch is
unreachable on accepted proofs at the prescribed budget. -/
def readMove : Program 2 :=
  let len := Lists.size.apply₁ (.proj 0 : Program 2)
  let i : Program 2 := .proj 1
  let index := pred.apply₁ (sub.apply₂ len i)
  pred.apply₁ (Lists.lookup.apply₂ (.proj 0) index)

theorem eval_readMove (h : List Move) (i : Nat) (hi : i < h.length) :
    readMove.eval (two (tape h) i) = h[i].code := by
  have lt : h.length - i - 1 < h.reverse.length := by rw [List.length_reverse]; omega
  have eq : h.reverse[h.length-i-1] = h[i] := by
    rw [List.getElem_reverse]
    congr 1
    omega
  simp only [readMove,tape,app₁,app₂,project,first₂,last₂,Lists.eval_size,List.length_reverse,
    eval_sub,eval_pred,Lists.eval_lookup,List.getElem?_eq_getElem lt,eq,Option.map_some,
    optionNatCode,Nat.add_sub_cancel]

end TimeTravelZF.Arithmetic.Program.Batch
