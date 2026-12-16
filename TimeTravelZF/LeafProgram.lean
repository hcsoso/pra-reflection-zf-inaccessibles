import TimeTravelZF.LogicalProgram

/-! A direct leaf selects a denial and its argument. The numerical
driver supplies the state and table and places the result on the tape. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def leafInput (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) :=
  three (instruction t) (listCode formulaCode Γ) (pair (frameCode w) (slotsCode xs))

private def leafWith (args invokeP : Program 3) : Program 3 :=
  let z : Program 3 := .proj 2
  let s := pred.apply₁ (leftCode.apply₁ (rightCode.apply₁ z))
  let c := rightCode.apply₁ (rightCode.apply₁ z)
  let head := rightCode.apply₁ (tagP (tagP (leftCode.apply₁ c)))
  let req := args.apply₃ (leftCode.apply₁ head) (rightCode.apply₁ head) (rightCode.apply₁ c)
  invokeP.apply₃ (.proj 1) s req

def leafCode (args : Program 3) := leafWith args invoke

private theorem leaf_eval (args invokeP : Program 3) (N p s h i pc w xs : Nat) :
    let metaData := (unpair (tag i)).2
    (leafWith args invokeP).eval
      (three N p (pair h (pair (s+1) (pair (node i pc) (pair w xs))))) =
      invokeP.eval (three p s (args.eval (three (unpair metaData).1 (unpair metaData).2
        (pair w xs)))) := by
  simp only [leafWith, app₁, app₃, eval_tagP, project, second₃, last₃, eval_leftCode, eval_rightCode,
    eval_pred, Nat.add_sub_cancel, unpair_pair, tag_node]

def Supplies (args : Program 3) (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots)
    (N : Nat) (s : State) (c : Resumption) : Prop :=
  ∃ d a, args.eval (leafInput t Γ w xs) = pair (evidenceCode d) (evidenceCode a) ∧
    call N s d a = some c

theorem eval_leafCode {args : Program 3} {t : Tree} {Γ : Ctx} {w : Frame} {xs : Slots}
    {N : Nat} {s : State} {c : Resumption} {P : List Site} {u : Output}
    (h : Supplies args t Γ w xs N s c) (hd : dispatch P c = some u)
    (moves : List Move) (pc : Nat) :
    (leafCode args).eval (three N (rows P)
      (pack moves s (controlCode address (.proof t Γ w xs pc)))) = outputCode address u := by
  obtain ⟨d,a,he,hc⟩ := h
  have metaEq : (unpair (tag (address t Γ))).2 =
      pair (instruction t) (listCode formulaCode Γ) := by
    cases t <;> simp only [address, cell, tag_node, unpair_pair]
  unfold leafInput at he
  rw [leafCode, pack, controlCode, leaf_eval args invoke]
  simp only [metaEq, unpair_pair, he]
  exact (eval_invoke address (Option.bind_eq_some_iff.mpr ⟨c,hc,hd⟩)).1

def OnRoute (r : Route) (z : Config) : Prop :=
  match z.control with
  | .proof t .. => route t = r
  | .special .. => False

theorem leaf_block {args : Program 3} {r : Route} (ordinary : r ≠ .other)
    (correct : ∀ {P N s moves t Γ w xs pc o}, route t = r →
      direct P N s moves t Γ w xs pc = some o →
      ∃ c, Supplies args t Γ w xs N s c ∧ dispatch P c = some o)
    {P : List Site} {N : Nat} {z u : Config} {batch : List Move}
    (ht : OnRoute r z) (out : block handler P N z = some u)
    (ext : u.history = z.history ++ batch) :
    (leafCode args).eval (three N (rows P) (pack z.history z.board (annotation z))) =
      pair (tape batch) (annotation u) := by
  obtain ⟨h,s,L,c⟩ := z
  cases c with
  | special => contradiction
  | proof t Γ w xs pc =>
    change route t = r at ht
    have done : deferred (.proof t Γ w xs pc) = false := by
      rw [deferred, ht]
      cases r <;> first | rfl | contradiction
    simp only [block, done, Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp out
    obtain ⟨c,hc,hd⟩ := correct ht ho
    change h ++ [o.move] = h ++ batch at ext
    cases List.append_cancel_left ext
    exact eval_leafCode hc hd h pc

end TimeTravelZF.Aux.Replay.Numeric
