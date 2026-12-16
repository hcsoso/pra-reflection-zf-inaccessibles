import TimeTravelZF.TriggerRecordProgram
import TimeTravelZF.RenameProgram

/-! Compute the actual context keys of the last two instructions. The
insertion matrix preserves its first free index. The collection matrix
interchanges the first two free indices and skips the new set. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.TriggerKeys
open Arithmetic Arithmetic.Program Coding Stopping Lowering

private def embedStep : Program 2 :=
  let i : Program 2 := .proj 0
  let t := tagP i
  let p := bodyP i
  let get := fun v => readTable.apply₃ i (.proj 1) v
  ifLt t (constNat 2 2) i
    (nodeCode.apply₂ (add.apply₂ t (constNat 2 6))
      (ifLt t (constNat 2 3) (get p)
        (ifLt t (constNat 2 4)
          (pairCode.apply₂ (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p))) (get p))))

def embedCode := course embedStep

private theorem embed_node (t p : Nat) :
    embedCode.eval (Fin.cases (node t p) Fin.elim0) =
    let get := fun v => embedCode.eval (Fin.cases v Fin.elim0)
    if t < 2 then node t p else node (t+6)
      (if t < 3 then get p else if t < 4 then
        pair (get (unpair p).1) (get (unpair p).2) else get p) := by
  have hp := right_lt_node t p
  have ha := Nat.lt_of_le_of_lt (unpair_fst_le p) hp
  have hb := Nat.lt_of_le_of_lt (unpair_snd_le p) hp
  unfold embedCode
  rw [eval_course]
  conv => lhs; arg 1; unfold embedStep
  simp only [app₁, app₂, app₃, project, first₂, last₂, eval_tagP, tag_node, eval_bodyP,
    body_node, eval_ifLt, eval_constNat, eval_add, eval_leftCode, eval_rightCode,
    eval_pairCode, eval_nodeCode, eval_readTable embedStep hp, eval_readTable embedStep ha,
    eval_readTable embedStep hb]

theorem eval_embedCode (C : ZF.Formula) :
    embedCode.eval (Fin.cases C.code Fin.elim0) = formulaCode (F.embed C) := by
  induction C <;> simp [ZF.Formula.code, F.embed, formulaCode, embed_node, unpair_pair, *]

def keepFirst : Program 2 :=
  let i : Program 2 := .proj 0
  ifZero.apply₃ i i (succ.apply₁ i)

def swapFirst : Program 2 :=
  let i : Program 2 := .proj 0
  ifZero.apply₃ i (constNat 2 1) (ifLt i (constNat 2 2) (constNat 2 0) (succ.apply₁ i))

theorem eval_keepFirst (i : Nat) : keepFirst.eval (two i 0) = ZF.up Nat.succ i := by
  simp only [keepFirst, app₃, project, first₂, eval_ifZero]
  cases i <;> rfl

theorem eval_swapFirst (i : Nat) : swapFirst.eval (two i 0) = Relation.args 1 0 3 i := by
  simp only [swapFirst, app₃, project, first₂, eval_ifZero, eval_ifLt, eval_constNat]
  match i with
  | 0 | 1 => rfl
  | j+2 =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

def matrix (s : Program 2) : Program 1 :=
  embedCode.apply₁ ((formulaRename s).apply₂ (.proj 0) (.zero 1))

theorem eval_matrix (s : Program 2) (σ : Nat → Nat) (h : ∀ i, s.eval (two i 0) = σ i)
    (C : ZF.Formula) :
    (matrix s).eval (Fin.cases C.code Fin.elim0) = formulaCode (F.embed (C.rename σ)) := by
  change embedCode.eval (Fin.cases ((formulaRename s).eval (two C.code 0)) Fin.elim0) = _
  rw [eval_formulaRename, show (fun i => s.eval (two i 0)) = σ from funext h, eval_embedCode]

private def conjP {m : Nat} (a b : Program m) := fixed 9 (pairCode.apply₂ a b)
private def rel {m : Nat} (t : Nat) (a b : Program m) := fixed t (pairCode.apply₂ a b)

def insertWith (subP : Program 1) : Program 1 :=
  let i := leftCode
  let b := leftCode.apply₁ rightCode
  let d := subP.apply₁ (rightCode.apply₁ rightCode)
  let z := constNat 1 0
  let one := constNat 1 1
  let m := rel 1 z one
  let bad := fun p => fixed 8 (fixed 10 p)
  let left := bad (conjP m (fixed 8 d))
  let right := bad (conjP (rel 2 z one) (conjP d (fixed 8 m)))
  fixed 10 (conjP (rel 2 (add.apply₂ i one) z)
    (conjP (rel 2 z (add.apply₂ b one)) (conjP left right)))

def collectWith (subP : Program 1) : Program 1 :=
  let d := subP.apply₁ rightCode
  let mem := rel 1 (constNat 1 0)
  let twoP := constNat 1 2
  fixed 10 (fixed 8 (fixed 10 (conjP (mem (add.apply₂ leftCode twoP))
    (conjP (fixed 10 d) (fixed 8 (fixed 10 (conjP (mem twoP) d)))))))

def insertKey := insertWith (matrix keepFirst)
def collectKey := collectWith (matrix swapFirst)

theorem eval_insertKey (i b : Nat) (C : ZF.Formula) :
    insertKey.eval (Fin.cases (pair i (pair b C.code)) Fin.elim0) =
      formulaCode (insertAt i b C) := by
  simp only [insertKey, insertWith, conjP, rel, fixed, app₁, app₂, eval_leftCode, eval_rightCode,
    unpair_pair, eval_constNat, eval_pairCode, eval_nodeCode, eval_add,
    eval_matrix keepFirst _ eval_keepFirst, insertAt, failures, F.embed_rename, formulaCode]

theorem eval_collectKey (a : Nat) (C : ZF.Formula) :
    collectKey.eval (Fin.cases (pair a C.code) Fin.elim0) = formulaCode (collect a C) := by
  simp only [collectKey, collectWith, conjP, rel, fixed, app₁, app₂, eval_leftCode, eval_rightCode,
    unpair_pair, eval_constNat, eval_pairCode, eval_nodeCode, eval_add,
    eval_matrix swapFirst _ eval_swapFirst, collect, Relation.atPair, formulaCode]

end TimeTravelZF.Aux.Replay.Numeric.TriggerKeys
