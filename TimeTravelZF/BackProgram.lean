import TimeTravelZF.SpecialProgram

/-! A failed membership test and a failed collection test share a first
trip. The next draw uses the seed as it occurs on the restored board. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.ReturnPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

def backMove (q : Program 3) := tripP (inc q 1) (inc q 2) (inc q 1) (inc q 2) (inc q 1)

theorem eval_backMove (q : Program 3) (ρ : Fin 3 → Nat) :
    (backMove q).eval ρ = (Trigger.back (q.eval ρ)).code := by
  simp only [backMove, tripP, fixed, mk, inc, lit, app₂, eval_constNat, eval_pairCode,
    eval_nodeCode, eval_add, Trigger.back, Move.code]

private def backWith (go : Program 3) (baseP : Program 2) (width : Program 1)
    (reply : Program 3) : Program 3 :=
  let m := backMove first
  let past := fst (.proj 1)
  let out := pred.apply₁ (go.apply₃ (.proj 0) (inc board 1) (cons m (lit 0)))
  let x := baseP.apply₂ out (cons m past)
  reply.apply₃ first (width.apply₁ out) (mk x head)

def backPlan (reply : Program 3) := backWith runBlock retainedBase boardWidth reply

private theorem back_eq (go : Program 3) (baseP : Program 2) (width : Program 1)
    (reply : Program 3) (N h s w xs : Nat) :
    (backWith go baseP width reply).eval (three N (pair h s) (pair w xs)) =
      let q := objectAt.eval (two w 0)
      let m := (Trigger.back q).code
      let b := go.eval (three N (s+1) (node m 0)) - 1
      reply.eval (three q (width.eval (Fin.cases b Fin.elim0))
        (pair (baseP.eval (two b (node m h))) (tag xs))) := by
  simp only [backWith, fst, board, first, head, slots, inc, mk, cons, lit,
    eval_backMove, eval_tagP, app₁, app₂, app₃, project, first₃, second₃, last₃,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pred, eval_add, eval_constNat,
    eval_pairCode, eval_nodeCode]

def nextBase (N : Nat) (z : Config) (q : Nat) :=
  retained N (seed N) (z.history ++ [Trigger.back q]) 0

theorem eval_backPlan (reply : Program 3) {N q : Nat} {z : Config} {w : Frame}
    {params : List Nat} {s : State} (B : Body) (e : Evidence)
    (ok : run N (seed N) z.history = some z.board) (hr : w.reps = q :: params)
    (hs : step N z.board (Trigger.back q) = some s) :
    (backPlan reply).eval (specialInput N z w [(B,e)]) =
      reply.eval (three q s.now.dots.length (pair (nextBase N z q) (evidenceCode e))) := by
  have one : run N z.board [Trigger.back q] = some s := by simp [run, hs]
  have play : run N (seed N) (z.history ++ [Trigger.back q]) = some s := by
    rw [run_append, ok]; exact one
  have boardEq : runBlock.eval (three N (z.board.code+1) (node (Trigger.back q).code 0)) =
      s.code+1 := by
    change runBlock.eval (three N (z.board.code+1) (tape [Trigger.back q])) = _
    rw [eval_runBlock, one]; rfl
  rw [backPlan, specialInput, back_eq]
  simp only [eval_objectAt, first_rep hr, boardEq, Nat.add_sub_cancel, eval_boardWidth,
    ← tape_snoc, eval_retainedBase play, slots_cons, tag_node, nextBase]

def backBatch : Program 3 :=
  cons (drawP (fst (.proj 2)) (lit 2)) (cons (backMove (.proj 0)) (lit 0))

theorem eval_backBatch (q n x e : Nat) :
    backBatch.eval (three q n (pair x e)) = tape [Trigger.back q, .draw x 2] := by
  simp only [backBatch, eval_backMove, cons, drawP, fixed, mk, fst, lit, app₁, app₂, project,
    first₃, last₃, eval_leftCode, unpair_pair, eval_constNat, eval_pairCode, eval_nodeCode]
  rfl

def witnessData := bodyP (snd (.proj 2))
def components := bodyP (snd (bodyP (snd witnessData)))
def shift := inc (.proj 0) 2
def denialP := sendCode.apply₂ (snd components) shift

def sealReply : Program 3 :=
  let x := add.apply₂ shift (fst witnessData)
  let yes := sendCode.apply₂ (fst components) shift
  let frozen := mk x (mk (.proj 0) yes)
  let record := fixed 5 (mk (inc (.proj 1) 2) (mk (inc (.proj 1) 3) frozen))
  mk backBatch (mk denialP record)

theorem eval_sealReply (q x i : Nat) (s : State) (h yes no : Evidence) :
    sealReply.eval (three q s.now.dots.length
      (pair x (evidenceCode (.witness i (.pair h (.pair yes no)))))) =
      let f := ((q+2) + ·)
      request [Trigger.back q,.draw x 2] ((no.send f).send id)
        (Trigger.sealAt s (f i) q (yes.send f)) := by
  simp only [sealReply, eval_backBatch, shift, denialP, components, witnessData, snd, fst,
    mk, fixed, inc, lit, app₁, app₂, project, first₃, second₃, last₃, eval_bodyP,
    eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_pairCode, eval_nodeCode,
    eval_add, evidenceCode, body_node, eval_sendCode, request, Trigger.sealAt, send_same]

def collectionReply : Program 3 :=
  let q : Program 3 := .proj 0
  let n : Program 3 := .proj 1
  let off := inc n 3
  let i := pred.apply₁ q
  let cross := tripP i q (inc n 2) off i
  let supplied := bodyP (fst components)
  let y := add.apply₂ shift (fst supplied)
  let arg := sendCode.apply₂ (snd supplied) shift
  let member := fixed 1 (cons (add.apply₂ off q) (lit 0))
  let proof := fixed 3 (mk y (fixed 2 (mk member arg)))
  mk (cons cross backBatch) (mk (sendCode.apply₂ denialP off) proof)

theorem eval_collectionReply (q x i y : Nat) (s : State) (h arg no : Evidence) :
    collectionReply.eval (three q s.now.dots.length
      (pair x (evidenceCode (.witness i (.pair h (.pair (.witness y arg) no)))))) =
      let f := ((q+2) + ·)
      request [Trigger.back q,.draw x 2,Trigger.cross s q] ((no.send f).send (Trigger.offset s))
        (Trigger.collected s (f y) q (arg.send f)) := by
  simp only [collectionReply, eval_backBatch, shift, denialP, components, witnessData, snd, fst,
    mk, fixed, inc, lit, cons, tripP, app₁, app₂, project, first₃, second₃, last₃, eval_bodyP,
    eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_pairCode, eval_nodeCode,
    eval_add, eval_pred, evidenceCode, body_node, eval_sendCode, request, Trigger.collected,
    send_same, Trigger.cross, listCode_cons, listCode_nil, id_eq]
  rfl

end TimeTravelZF.Aux.Replay.Numeric.ReturnPlan
