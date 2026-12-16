import TimeTravelZF.BankProgram

/-! Select a proof instruction by its tag. Special returns bypass this
test even if the fields of a saved frame resemble a proof address. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

def atInstruction (k : Nat) (runP rest : Program 3) :=
  let c := rightCode.apply₁ (rightCode.apply₁ (.proj 2 : Program 3))
  ifZero.apply₃ (leftCode.apply₁ c) rest
    (ifOne (equalP (opcode.apply₁ c) (constNat 3 k)) runP rest)

def matchesTag (k : Nat) : Control → Bool
  | .proof t .. => decide (tag (instruction t) = k)
  | .special .. => false

theorem eval_atInstruction (k : Nat) (runP rest : Program 3) (N : Nat) (P : List Site)
    (z : Config) :
    (atInstruction k runP rest).eval (inputs N P z) =
      if matchesTag k z.control then runP.eval (inputs N P z) else rest.eval (inputs N P z) := by
  have ctl : (unpair (unpair (inputs N P z 2)).2).2 = controlCode address z.control := by
    simp only [inputs, last₃, pack, unpair_pair, annotation]
  simp only [atInstruction, app₃, app₁, project, eval_ifZero, eval_leftCode, eval_rightCode,
    eval_ifOne, eval_equalP, eval_constNat, ctl]
  cases z.control with
  | special w xs => simp [controlCode, matchesTag]
  | proof t Γ w xs pc =>
    rw [eval_opcode]
    simp only [matchesTag, decide_eq_true_eq, controlCode, unpair_pair,
      show node (address t Γ) pc ≠ 0 from node_ne_nil _ _, ↓reduceIte]

def withDraws (rest : Program 3) :=
  atInstruction 17 (prepared commonPlan)
    (atInstruction 21 (prepared bankPlan) (atInstruction 23 (prepared supplyPlan) rest))

def Handles (cond : Control → Prop) (prog : Program 3) (N : Nat) (t : Tree) : Prop :=
  ∀ z u batch, StateOK (cutTable t) (Least.tests N) N z → cond z.control →
    handler (cutTable t) N z = some u → u.history = z.history ++ batch →
    prog.eval (inputs N (cutTable t) z) = pair (tape batch) (annotation u)

theorem deferred_of_remaining {rest : Program 3} {N : Nat} {t : Tree}
    (later : Handles unresolved rest N t) : DeferredExecutes (withDraws rest) N t := by
  intro z u batch ok pending out ext
  have next := later z u batch ok
  rw [withDraws, eval_atInstruction, eval_atInstruction, eval_atInstruction]
  cases hc : z.control with
  | special w xs =>
    simp only [matchesTag, Bool.false_eq_true, ↓reduceIte]
    exact next (by rw [hc]; trivial) out ext
  | proof d Γ w xs pc =>
    rw [hc] at pending
    cases d <;> simp only [deferred, route] at pending <;> try contradiction
    all_goals simp [matchesTag, instruction, tag_node]
    case commonRoof =>
      apply common_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, hc] using out
    case bankExists =>
      apply bank_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, hc] using out
    case bankSupply =>
      apply supply_block ok.play hc _ ext
      simpa only [handler, withTriggers, build, hc] using out
    all_goals exact next (by rw [hc]; trivial) out ext

theorem executes_of_remaining {rest : Program 3} {N : Nat} {t : Tree}
    (later : Handles unresolved rest N t) : Executes (directCode (withDraws rest)) N t :=
  executes_of_deferred (deferred_of_remaining later)

end TimeTravelZF.Aux.Replay.Numeric
