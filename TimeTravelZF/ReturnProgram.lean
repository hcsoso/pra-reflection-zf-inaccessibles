import TimeTravelZF.TriggerProgram

/-! A proof address takes priority over the saved frame kind.
Only a special control enters the return dispatcher. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering ReturnPlan

private def selectReturn (l r c m rest : Program 3) : Program 3 :=
  let ctl := rightCode.apply₁ (rightCode.apply₁ (.proj 2 : Program 3))
  let kind := leftCode.apply₁ (leftCode.apply₁ (rightCode.apply₁ ctl))
  let test := fun i => ifLt (tagP kind) (constNat 3 i)
  let triggers := test 4 l (test 5 r c)
  let normal := ifOne (equalP kind (constNat 3 2)) m rest
  ifZero.apply₃ (leftCode.apply₁ ctl) (ifLt kind (constNat 3 3) normal triggers) rest

private def chooseReturn (ctl : Control) (l r c m rest : Nat) : Nat :=
  match ctl with
  | .proof .. => rest
  | .special w _ => match w.kind with
    | .positive | .regularity => rest
    | .minimum => m
    | .trigger .left _ => l
    | .trigger .right _ => r
    | .trigger (.collectAt _) _ => c

private theorem eval_selectReturn (l r c m rest : Program 3) (N : Nat) (P : List Site)
    (z : Config) :
    let ρ := inputs N P z
    (selectReturn l r c m rest).eval ρ =
      chooseReturn z.control (l.eval ρ) (r.eval ρ) (c.eval ρ) (m.eval ρ) (rest.eval ρ) := by
  have ctl : (unpair (unpair (inputs N P z 2)).2).2 = controlCode address z.control := by
    simp only [inputs, last₃, pack, unpair_pair, annotation]
  simp only [selectReturn, app₃, eval_ifZero, eval_ifOne, eval_equalP, eval_ifLt,
    eval_tagP, app₁, project, eval_leftCode, eval_rightCode, eval_constNat, ctl]
  cases z.control with
  | proof t Γ w xs pc =>
    simp only [chooseReturn, controlCode, unpair_pair,
      show node (address t Γ) pc ≠ 0 from node_ne_nil _ _, ↓reduceIte]
  | special w xs =>
    simp only [controlCode, frameCode, unpair_pair, ↓reduceIte, chooseReturn]
    have big (k a : Nat) (hk : 3 ≤ k) : ¬node k a < 3 := by
      have := left_lt_node k a
      omega
    cases w.kind with
    | trigger f A =>
      cases f <;> simp [kindCode, tag_node, big 3 _ (by decide), big 4 _ (by decide),
        big 5 _ (by decide)]
    | _ => simp [kindCode]

def withReturns (rest : Program 3) :=
  selectReturn (specialProgram leftPlan) (specialProgram (backPlan sealReply))
    (specialProgram (backPlan collectionReply)) (specialProgram minimumReply) rest

def remainingEntries : Control → Prop
  | .proof t Γ w xs pc => unresolved (.proof t Γ w xs pc)
  | .special w _ => w.kind = .regularity

theorem handles_returns {rest : Program 3} {N : Nat} {t : Tree}
    (last : Handles remainingEntries rest N t) : Handles unresolved (withReturns rest) N t := by
  intro z u batch ok pending out ext
  rw [withReturns, eval_selectReturn]
  cases hc : z.control with
  | proof d Γ w xs pc =>
    exact last z u batch ok (by rw [hc] at pending ⊢; exact pending) out ext
  | special w xs =>
    have ready := ok.ready
    rw [hc, Enabled] at ready
    rw [chooseReturn]
    cases hk : w.kind with
    | positive => exact (ready.1 hk).elim
    | regularity => exact last z u batch ok (by rw [hc]; exact hk) out ext
    | minimum =>
      apply minimum_block hc _ ext
      simpa [handler, withTriggers, build, withCollection, withInsert, withSeparation,
        withResponse, Reg.handle, Least.handle, hc, hk] using out
    | trigger f A =>
      cases f with
      | left =>
        apply left_block hc _ ext
        simpa only [handler, withTriggers, build, withCollection, withInsert, withSeparation,
          hc, hk] using out
      | right =>
        apply right_block ok.play hc _ ext
        simpa only [handler, withTriggers, build, withCollection, withInsert, withSeparation,
          hc, hk] using out
      | collectAt a =>
        apply collect_block ok.play hc _ ext
        simpa only [handler, withTriggers, build, withCollection, withInsert, withSeparation,
          withResponse, hc, hk] using out

theorem executes_of_entries {rest : Program 3} {N : Nat} {t : Tree}
    (last : Handles remainingEntries rest N t) :
    Executes (directCode (withDraws (withReturns rest))) N t :=
  executes_of_remaining (handles_returns last)

end TimeTravelZF.Aux.Replay.Numeric
