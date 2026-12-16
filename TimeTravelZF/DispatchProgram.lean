import TimeTravelZF.CallProgram
import TimeTravelZF.LogicalStep

/-! The saved frame determines whether a return needs a cut-table lookup.
The numerical dispatcher works for any common encoding of a tree with
its context in the instruction table and the active control. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game

abbrev Address := Tree → Ctx → Nat

def siteCode (addr : Address) (b : Site) := addr b.child (b.hole :: b.ctx)

def controlCode (addr : Address) : Control → Nat
  | .proof t Γ w xs pc => pair (node (addr t Γ) pc) (pair (frameCode w) (slotsCode xs))
  | .special w xs => pair 0 (pair (frameCode w) (slotsCode xs))

def outputCode (addr : Address) (u : Output) :=
  pair (tape [u.move]) (controlCode addr u.next)

def dispatchCode : Program 2 :=
  let r : Program 2 := .proj 1
  let saved := rightCode.apply₁ r
  let w := leftCode.apply₁ saved
  let kind := leftCode.apply₁ w
  let pc := leftCode.apply₁ (rightCode.apply₁ w)
  let addr := pred.apply₁ (Lists.lookup.apply₂ (.proj 0) pc)
  let target := ifZero.apply₃ kind (nodeCode.apply₂ addr (succ.apply₁ pc)) (constNat 2 0)
  pairCode.apply₂ (leftCode.apply₁ r) (pairCode.apply₂ target saved)

private theorem positive_iff (k : EntryKind) : kindCode k = 0 ↔ k = .positive := by
  cases k with
  | trigger t C => cases t <;> simp [kindCode] <;> exact node_ne_nil _ _
  | _ => simp [kindCode]

private theorem dispatch_eq (addr : Address) (P : List Site) (c : Resumption) :
    dispatchCode.eval (two (listCode (siteCode addr) P) (returnCode c)) =
      pair (tape [c.move]) (pair (if c.frame.kind = .positive then
        node (optionNatCode (P[c.frame.code]?.map (siteCode addr)) - 1) (c.frame.code+1)
        else 0) (pair (frameCode c.frame) (slotsCode c.inputs))) := by
  simp only [dispatchCode, returnCode, app₁, app₂, app₃, project, first₂, last₂,
    eval_leftCode, eval_rightCode, unpair_pair, frameCode, eval_pairCode, eval_ifZero,
    positive_iff, eval_nodeCode, eval_constNat, Lists.eval_lookup, eval_pred]
  rfl

theorem eval_dispatchCode (addr : Address) {P : List Site} {c : Resumption} {u : Output}
    (h : dispatch P c = some u) :
    dispatchCode.eval (two (listCode (siteCode addr) P) (returnCode c)) = outputCode addr u ∧
    u.move = c.move ∧ u.state = c.out := by
  rw [dispatch_eq]
  by_cases hp : c.frame.kind = .positive
  · cases hl : P[c.frame.code]? with
    | none => simp [dispatch, hp, hl] at h
    | some b =>
      simp [dispatch, hp, hl] at h
      subst u
      rw [ite_eq_left hp]
      exact ⟨rfl,rfl,rfl⟩
  · simp [dispatch, hp] at h
    subst u
    rw [ite_eq_right hp]
    exact ⟨rfl,rfl,rfl⟩

/-- Arguments are the site table, the current board state and the pair
of evidence codes. The output is ready for the numerical scheduler. -/
def invoke : Program 3 :=
  dispatchCode.apply₂ (.proj 0) (callCode.apply₃ (.proj 1)
    (leftCode.apply₁ (.proj 2)) (rightCode.apply₁ (.proj 2)))

theorem eval_invoke (addr : Address) {P : List Site} {N : Nat} {s : State}
    {denial arg : Evidence} {u : Output}
    (h : (call N s denial arg).bind (dispatch P) = some u) :
    let z := invoke.eval (three (listCode (siteCode addr) P) s.code
      (pair (evidenceCode denial) (evidenceCode arg)))
    z = outputCode addr u ∧
    runBlock.eval (three N (s.code+1) (unpair z).1) = u.state.code+1 := by
  obtain ⟨c,hc,hd⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he,hm,hs⟩ := eval_dispatchCode addr hd
  have hb := call_board hc
  rw [(eval_callCode hc).1, returnCode, unpair_pair] at hb
  simp only [invoke, app₂, app₁, app₃, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, unpair_pair, (eval_callCode hc).1, he]
  simp only [outputCode, hm, hs, unpair_pair, hb, and_self]

end TimeTravelZF.Aux.Replay.Numeric
