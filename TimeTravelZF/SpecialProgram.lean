import TimeTravelZF.DeferredProgram

/-! A special return uses the saved frame and the actual incoming slots.
Its plan lists all moves up to the final call. The dispatcher appends
that call using the board obtained by executing the plan. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def specialInput (N : Nat) (z : Config) (w : Frame) (xs : Slots) :=
  three N (pair (tape z.history) z.board.code) (pair (frameCode w) (slotsCode xs))

private def specialWith (plan finishP : Program 3) : Program 3 :=
  let z : Program 3 := .proj 2
  let board := leftCode.apply₁ (rightCode.apply₁ z)
  let data := rightCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ z))
  let env := pairCode.apply₂ (leftCode.apply₁ z) (pred.apply₁ board)
  finishP.apply₃ (.proj 0) (pairCode.apply₂ (.proj 1) board)
    (plan.apply₃ (.proj 0) env data)

def specialProgram (plan : Program 3) := specialWith plan afterCode

private theorem special_eq (plan finishP : Program 3) (N p h s w xs : Nat) :
    (specialWith plan finishP).eval (three N p (pair h (pair (s+1) (pair 0 (pair w xs))))) =
      finishP.eval (three N (pair p (s+1)) (plan.eval (three N (pair h s) (pair w xs)))) := by
  simp only [specialWith, app₁, app₂, app₃, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pairCode, eval_pred, Nat.add_sub_cancel]

theorem eval_specialProgram (plan : Program 3) (N : Nat) (P : List Site)
    {z : Config} {w : Frame} {xs : Slots} (hc : z.control = .special w xs) :
    (specialProgram plan).eval (inputs N P z) =
      afterCode.eval (three N (pair (rows P) (z.board.code+1))
        (plan.eval (specialInput N z w xs))) := by
  rw [specialProgram, inputs, pack, annotation, hc, controlCode, special_eq]
  rfl

theorem resume_after {N : Nat} {P : List Site} {z u : Config} {s : State}
    {moves batch : List Move} {d a : Evidence} {c : Resumption}
    (play : run N z.board moves = some s) (hc : call N s d a = some c)
    (out : resumeBlock P z moves c = some u) (ext : u.history = z.history ++ batch) :
    afterCode.eval (three N (pair (rows P) (z.board.code+1)) (request moves d a)) =
      pair (tape batch) (annotation u) := by
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp out
  change z.history ++ moves ++ [o.move] = z.history ++ batch at ext
  rw [List.append_assoc] at ext
  rw [← List.append_cancel_left ext]
  exact eval_afterCode play (Option.bind_eq_some_iff.mpr ⟨c,hc,ho⟩)

theorem send_same (e : Evidence) : e.send id = e := by
  induction e using Evidence.send.induct <;> simp_all [Evidence.send]

namespace ReturnPlan
open Plans

def board := rightCode.apply₁ (.proj 1 : Program 3)
def slots := rightCode.apply₁ (.proj 2 : Program 3)
def head := tagP slots
def first := objectAt.apply₂ (leftCode.apply₁ (.proj 2)) (lit 0)
def fst (p : Program 3) := leftCode.apply₁ p
def snd (p : Program 3) := rightCode.apply₁ p
def tripP (x z y t j : Program 3) := fixed 1 (mk x (mk z (mk y (mk t j))))

theorem first_rep {w : Frame} {i : Nat} {is : List Nat} (hr : w.reps = i :: is) :
    w.rep 0 = i := by simp [Frame.rep, hr, List.getD]

def leftPlan : Program 3 :=
  let both := bodyP (snd (bodyP head))
  let recData := bodyP (fst both)
  let y := fst recData
  let t := fst (snd recData)
  let saved := snd (snd (snd recData))
  let trip := tripP first (inc first 1) y t (fst saved)
  let width := markWidth.apply₂ board t
  mk (cons trip (lit 0)) (mk (sendCode.apply₂ (snd both) width) (snd saved))

theorem eval_leftPlan (N : Nat) (z : Config) (w : Frame) {i : Nat} {is : List Nat}
    (hr : w.reps = i :: is) (B : Body) (v y t a j : Nat) (e d : Evidence)
    {mark : Dot} (hm : z.board.now.dots[t]? = some mark) :
    leftPlan.eval (specialInput N z w [(B,.witness v (.pair (.seal y t a j e) d))]) =
      request [.trip i (i+1) y t j] (d.send (mark.hist.length + ·)) (e.send id) := by
  simp only [leftPlan, specialInput, fst, snd, board, slots, head, first, tripP, mk, cons,
    fixed, lit, inc, eval_tagP, eval_bodyP, app₁, app₂, project, second₃, last₃,
    eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, slots_cons, evidenceCode,
    tag_node, body_node, eval_objectAt, first_rep hr, eval_markWidth _ _ _ hm, eval_sendCode,
    eval_pairCode, eval_nodeCode, eval_add, request, send_same]
  rfl

theorem left_block {N : Nat} {P : List Site} {z u : Config} {w : Frame} {xs : Slots}
    {batch : List Move} (hc : z.control = .special w xs)
    (out : leftCall P N z w xs = some u) (ext : u.history = z.history ++ batch) :
    (specialProgram leftPlan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  rw [eval_specialProgram _ _ _ hc]
  unfold leftCall at out
  split at out <;> try contradiction
  rename_i v params hr
  split at out <;> try contradiction
  rename_i B x m d
  cases m <;> simp only [openCall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at out <;> try contradiction
  case «seal» y t a j e =>
    obtain ⟨p,hp,done⟩ := out
    obtain ⟨mark,hm,b,stepOk,c,callOk,rfl⟩ := hp
    rw [eval_leftPlan N z w hr B x y t a j e d hm]
    refine resume_after ?_ callOk done ext
    simp only [run, stepOk, Option.bind_some]
  all_goals simp at out

end ReturnPlan
end TimeTravelZF.Aux.Replay.Numeric
