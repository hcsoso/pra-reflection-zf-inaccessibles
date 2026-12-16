import TimeTravelZF.RegularProgram

/-! Once the earlier special returns have been handled, the only
remaining zero address is a regularity challenge. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game RegularPlan

def onSpecial (yes no : Program 3) : Program 3 :=
  let c := rightCode.apply₁ (rightCode.apply₁ (.proj 2 : Program 3))
  ifZero.apply₃ (leftCode.apply₁ c) yes no

def isSpecial : Control → Bool
  | .special .. => true
  | .proof .. => false

theorem eval_onSpecial (yes no : Program 3) (N : Nat) (P : List Site) (z : Config) :
    (onSpecial yes no).eval (inputs N P z) =
      if isSpecial z.control then yes.eval (inputs N P z) else no.eval (inputs N P z) := by
  have eq : (unpair (unpair (inputs N P z 2)).2).2 = controlCode address z.control := by
    simp only [inputs, last₃, pack, unpair_pair, annotation]
  simp only [onSpecial, app₃, app₁, project, eval_leftCode, eval_rightCode, eq, eval_ifZero]
  cases z.control with
  | special => simp [isSpecial, controlCode]
  | proof t Γ w xs pc =>
    simp only [isSpecial, controlCode, unpair_pair, Bool.false_eq_true,
      show node (address t Γ) pc ≠ 0 from node_ne_nil _ _, ↓reduceIte]

def withRegular (rest : Program 3) :=
  onSpecial (useArgs renewedArgs) (atInstruction 20 (useArgs initialArgs) rest)

def threeEntries : Control → Prop
  | .proof (.insertFailures ..) .. | .proof (.collection ..) .. | .proof (.least ..) .. => True
  | _ => False

theorem handles_regular {rest : Program 3} {N : Nat} {t : Tree}
    (last : Handles threeEntries rest N t) : Handles remainingEntries (withRegular rest) N t := by
  intro z u batch ok pending out ext
  rw [withRegular, eval_onSpecial, eval_atInstruction]
  cases hc : z.control with
  | special w xs =>
    have hk : w.kind = .regularity := by rw [hc] at pending; exact pending
    simp only [isSpecial, ↓reduceIte]
    apply again_block ok.play hc _ ext
    simpa only [handler, withTriggers, build, withCollection, withInsert, withSeparation,
      withResponse, Reg.handle, hc, hk, ↓reduceIte] using out
  | proof d Γ w xs pc =>
    rw [hc] at pending
    cases d <;> simp only [remainingEntries, unresolved] at pending <;> try contradiction
    all_goals simp [isSpecial, matchesTag, instruction, Lowering.tag_node]
    case regular =>
      apply start_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, withCollection, withInsert, withSeparation,
        withResponse, Reg.handle, hc] using out
    all_goals exact last z u batch ok (by rw [hc]; trivial) out ext

theorem executes_of_three {rest : Program 3} {N : Nat} {t : Tree}
    (last : Handles threeEntries rest N t) :
    Executes (directCode (withDraws (withReturns (withRegular rest)))) N t :=
  executes_of_entries (handles_regular last)

end TimeTravelZF.Aux.Replay.Numeric
