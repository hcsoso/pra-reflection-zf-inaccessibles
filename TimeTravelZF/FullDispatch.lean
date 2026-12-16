import TimeTravelZF.TriggerPlan

/-! The retained base is stable during a string of draws. This makes
both trigger batches computable before the first draw. The final call
still uses the board after the entire batch. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering
open TriggerKeys TriggerRecord TriggerPlan

variable {P : List Site} {N pc i b a : Nat} {z u : Config} {batch : List Move}
    {Γ : Ctx} {w : Frame} {xs : Slots} {C : ZF.Formula}

theorem collection_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof (.collection a C) Γ w xs pc)
    (out : makeCollection P N z Γ w xs a C = some u) (ext : u.history = z.history ++ batch) :
    (start collectPlan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [makeCollection, bind, Option.bind_eq_some_iff] at out
  obtain ⟨s,first,v,second,done⟩ := out
  rw [same_base ok first] at second done
  rw [List.append_assoc] at done
  let x := retained N (seed N) z.history 0
  have play : run N z.board [.draw x 4, .draw x 2] = some v := by
    simp only [run, step, x, first, second, Option.bind_some]
  have finishEq := eval_finish play done ext
  rw [eval_start _ _ ok hc, collectPlan]
  refine Eq.trans (congrArg (fun q => afterCode.eval (three N (pair (rows P) (z.board.code+1)) q))
    (eval_attach ?_ ?_)) finishEq
  · rw [instruction, body_node, eval_collectKey]
  · rw [collect_expr, eval_collection first x w a C, eval_collectionBatch]

theorem insertion_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof (.insertFailures i b C) Γ w xs pc)
    (out : makeInsert P N z Γ w xs i b C = some u) (ext : u.history = z.history ++ batch) :
    (start insertPlan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [makeInsert, bind, Option.bind_eq_some_iff] at out
  obtain ⟨s,first,v,second,o,third,done⟩ := out
  rw [same_base (drawPlay ok first) second] at third done
  rw [same_base ok first] at second third done
  simp only [List.append_assoc, List.cons_append, List.nil_append] at done
  let y := retained N (seed N) z.history 0
  have play : run N z.board [.draw (w.rep i) 2, .draw y 2, .draw y 2] = some o := by
    simp only [run, step, y, first, second, third, Option.bind_some]
  have finishEq := eval_finish play done ext
  rw [eval_start _ _ ok hc, insertPlan]
  refine Eq.trans (congrArg (fun q => afterCode.eval (three N (pair (rows P) (z.board.code+1)) q))
    (eval_attach ?_ ?_)) finishEq
  · rw [instruction, body_node, eval_insertKey]
  · rw [insert_expr, eval_insertion first second y w C, eval_insertionBatch]

def triggerStarts := atInstruction 18 (start insertPlan) (start collectPlan)

theorem handles_triggers (N : Nat) (t : Tree) : Handles twoEntries triggerStarts N t := by
  intro z u batch ok pending out ext
  rw [triggerStarts, eval_atInstruction]
  cases hc : z.control with
  | special w xs => rw [hc] at pending; contradiction
  | proof d Γ w xs pc =>
    rw [hc] at pending
    cases d <;> simp only [twoEntries] at pending <;> try contradiction
    all_goals simp [matchesTag, instruction, tag_node]
    case insertFailures =>
      apply insertion_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, withCollection, withInsert, hc] using out
    case collection =>
      apply collection_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, withCollection, hc] using out

def execute : Program 3 := route triggerStarts

theorem executes (N : Nat) (t : Tree) : Executes execute N t :=
  executes_of_two (handles_triggers N t)

end TimeTravelZF.Aux.Replay.Numeric
