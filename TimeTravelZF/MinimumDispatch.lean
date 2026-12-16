import TimeTravelZF.MinimumProgram

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def withMinimum (rest : Program 3) := atInstruction 26 (prepared MinPlan.plan) rest

def twoEntries : Control → Prop
  | .proof (.insertFailures ..) .. | .proof (.collection ..) .. => True
  | _ => False

theorem handles_minimum {rest : Program 3} {N : Nat} {t : Tree}
    (last : Handles twoEntries rest N t) : Handles threeEntries (withMinimum rest) N t := by
  intro z u batch ok pending out ext
  rw [withMinimum, eval_atInstruction]
  cases hc : z.control with
  | special w xs => rw [hc] at pending; contradiction
  | proof d Γ w xs pc =>
    rw [hc] at pending
    cases d <;> simp only [threeEntries] at pending <;> try contradiction
    all_goals simp [matchesTag, instruction, tag_node]
    case least =>
      apply MinPlan.start_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, withCollection, withInsert, withSeparation,
        withResponse, Reg.handle, Least.handle, hc] using out
    all_goals exact last z u batch ok (by rw [hc]; trivial) out ext

def route (rest : Program 3) :=
  directCode (withDraws (withReturns (withRegular (withMinimum rest))))

theorem executes_of_two {rest : Program 3} {N : Nat} {t : Tree}
    (last : Handles twoEntries rest N t) : Executes (route rest) N t :=
  executes_of_three (handles_minimum last)

end TimeTravelZF.Aux.Replay.Numeric
