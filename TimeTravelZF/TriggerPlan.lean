import TimeTravelZF.TriggerKeys

/-! A trigger needs the original archive clock as well as the current
width. Supply both to the batch constructor before executing any draw. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.TriggerPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans
open TriggerRecord TriggerKeys

def input (N : Nat) (z : Config) (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) :=
  three (pair (retained N (seed N) z.history 0)
    (pair z.board.now.dots.length z.board.archive.length))
    (pair (instruction t) (listCode formulaCode Γ)) (pair (frameCode w) (slotsCode xs))

private def drive (baseP : Program 2) (dims : Program 1) (prep afterP : Program 3) : Program 3 :=
  let z : Program 3 := .proj 2
  let board := leftCode.apply₁ (rightCode.apply₁ z)
  let s := pred.apply₁ board
  let c := rightCode.apply₁ (rightCode.apply₁ z)
  let info := rightCode.apply₁ (tagP (tagP (leftCode.apply₁ c)))
  let first := Plans.mk (baseP.apply₂ s (leftCode.apply₁ z)) (dims.apply₁ s)
  let q := prep.apply₃ first info (rightCode.apply₁ c)
  afterP.apply₃ (.proj 0) (Plans.mk (.proj 1) board) q

private theorem drive_eq (baseP : Program 2) (dims : Program 1) (prep afterP : Program 3)
    (N P s h i pc w xs : Nat) :
    (drive baseP dims prep afterP).eval
      (three N P (pair h (pair (s+1) (pair (node i pc) (pair w xs))))) =
    afterP.eval (three N (pair P (s+1)) (prep.eval (three
      (pair (baseP.eval (two s h)) (dims.eval (Fin.cases s Fin.elim0)))
      (unpair (tag i)).2 (pair w xs)))) := by
  simp only [drive, Plans.mk, app₁, app₂, app₃, eval_tagP, project, first₃, second₃, last₃,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, eval_pred, Nat.add_sub_cancel, tag_node]

def start (prep : Program 3) := drive retainedBase dimensions prep afterCode

theorem eval_start (prep : Program 3) (P : List Site) {N pc : Nat} {z : Config}
    {t : Tree} {Γ : Ctx} {w : Frame} {xs : Slots}
    (ok : run N (seed N) z.history = some z.board) (hc : z.control = .proof t Γ w xs pc) :
    (start prep).eval (inputs N P z) =
      afterCode.eval (three N (pair (rows P) (z.board.code+1))
        (prep.eval (input N z t Γ w xs))) := by
  have eq : (unpair (tag (address t Γ))).2 = pair (instruction t) (listCode formulaCode Γ) := by
    cases t <;> simp only [address, cell, tag_node, unpair_pair]
  rw [start, inputs, pack, annotation, hc, controlCode, drive_eq, eq, eval_dimensions,
    eval_retainedBase ok]
  rfl

def attach (key : Program 1) (batchP : Program 3) :=
  Plans.mk (leftCode.apply₁ batchP)
    (Plans.mk (Plans.get (fixed 8 (key.apply₁ payload))) (rightCode.apply₁ batchP))

theorem eval_attach {key : Program 1} {batchP : Program 3}
    {N : Nat} {z : Config} {t : Tree} {Γ : Ctx} {w : Frame} {xs : Slots}
    {A : F} {e : Evidence} {h : List Move}
    (hk : key.eval (Fin.cases (body (instruction t)) Fin.elim0) = formulaCode A)
    (hb : batchP.eval (input N z t Γ w xs) = pair (tape h) (evidenceCode e)) :
    (attach key batchP).eval (input N z t Γ w xs) = requestFor h Γ xs A e := by
  unfold input at hb ⊢
  simp only [attach, Plans.mk, Plans.get, fixed, payload, app₁, app₂, app₃, project, second₃,
    last₃, eval_bodyP, eval_leftCode, eval_rightCode, unpair_pair, hb, hk, eval_nodeCode,
    eval_constNat, eval_pairCode, requestFor, formulaCode]

def collectBatchWith (record batchP : Program 3) :=
  let frame := leftCode.apply₁ (.proj 2 : Program 3)
  let d := record.apply₃ frame widthP payload
  batchP.apply₃ base (leftCode.apply₁ widthP) d

def insertBatchWith (record batchP : Program 3) :=
  let frame := leftCode.apply₁ (.proj 2 : Program 3)
  let x := objectAt.apply₂ frame (leftCode.apply₁ payload)
  let C := rightCode.apply₁ (rightCode.apply₁ payload)
  let d := record.apply₃ frame widthP C
  batchP.apply₃ (Plans.mk x base) (leftCode.apply₁ widthP) d

def collectPlan := attach collectKey (collectBatchWith collection collectionBatch)
def insertPlan := attach insertKey (insertBatchWith insertion insertionBatch)

variable (N : Nat) (z : Config) (Γ : Ctx) (w : Frame) (xs : Slots)

theorem collect_expr (record batchP : Program 3) (a : Nat) (C : ZF.Formula) :
    (collectBatchWith record batchP).eval (input N z (.collection a C) Γ w xs) =
    batchP.eval (three (retained N (seed N) z.history 0) z.board.now.dots.length
      (record.eval (three (frameCode w) (pair z.board.now.dots.length z.board.archive.length)
        (pair a C.code)))) := by
  simp only [collectBatchWith, input, instruction, base, widthP, payload, app₁, app₃, project,
    first₃, second₃, last₃, eval_bodyP, body_node, eval_leftCode, eval_rightCode, unpair_pair]

theorem insert_expr (record batchP : Program 3) (i b : Nat) (C : ZF.Formula) :
    (insertBatchWith record batchP).eval (input N z (.insertFailures i b C) Γ w xs) =
    batchP.eval (three (pair (w.rep i) (retained N (seed N) z.history 0)) z.board.now.dots.length
      (record.eval (three (frameCode w) (pair z.board.now.dots.length z.board.archive.length)
        C.code))) := by
  simp only [insertBatchWith, input, instruction, Plans.mk, base, widthP, payload,
    app₁, app₂, app₃, project, first₃, second₃, last₃, eval_bodyP, body_node,
    eval_leftCode, eval_rightCode, unpair_pair, eval_objectAt, eval_pairCode]

end TimeTravelZF.Aux.Replay.Numeric.TriggerPlan
