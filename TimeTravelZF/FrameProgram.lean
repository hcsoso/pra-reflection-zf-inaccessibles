import TimeTravelZF.SlotProgram

/-! The numerical and object environments are independent. Both lookups
return zero beyond the last binding, as in the replay interpreter. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Coding Stopping Lowering

def getDefault : Program 2 := pred.apply₁ Lists.lookup

theorem eval_getDefault (ns : List Nat) (i : Nat) :
    getDefault.eval (two (listCode id ns) i) = ns.getD i 0 := by
  rw [getDefault, app₁, Lists.eval_lookup, eval_pred, List.getD]
  cases ns[i]? <;> rfl

private def numberStep : Program 3 :=
  let i : Program 3 := .proj 0
  let k := tagP i
  let p := bodyP i
  let get := fun x => readTable.apply₃ i (.proj 1) x
  let a := get (leftCode.apply₁ p)
  let b := get (rightCode.apply₁ p)
  let test := fun j => ifLt k (constNat 3 j)
  test 1 (getDefault.apply₂ (.proj 2) p)
    (test 2 (constNat 3 0) (test 3 (add.apply₂ (get p) (constNat 3 1))
      (test 4 (add.apply₂ a b) (mul.apply₂ a b))))

def numberValue := paramCourse numberStep

private theorem number_node (k p ns : Nat) :
    numberValue.eval (two (node k p) ns) =
      let get := fun v => numberValue.eval (two v ns)
      let a := get (unpair p).1
      let b := get (unpair p).2
      if k < 1 then getDefault.eval (two ns p) else if k < 2 then 0
      else if k < 3 then get p + 1 else if k < 4 then a + b else a * b := by
  have hp := right_lt_node k p
  have hl := Nat.lt_of_le_of_lt (unpair_fst_le p) hp
  have hr := Nat.lt_of_le_of_lt (unpair_snd_le p) hp
  unfold numberValue
  rw [eval_paramCourse]
  conv => lhs; arg 1; unfold numberStep
  simp only [eval_ifLt, eval_tagP, eval_bodyP, app₁, app₂, app₃, project, first₃, second₃,
    last₃, tag_node, body_node, eval_leftCode, eval_rightCode, eval_constNat, eval_add,
    eval_mul, eval_readTable_param numberStep ns hp, eval_readTable_param numberStep ns hl,
    eval_readTable_param numberStep ns hr]

theorem eval_numberValue (t : Num) (ns : List Nat) :
    numberValue.eval (two t.code (listCode id ns)) = t.eval ns := by
  induction t <;> simp [Signed.Term.code, Signed.Term.eval, number_node, eval_getDefault, *]

def bindings : Program 1 :=
  rightCode.apply₁ (rightCode.apply₁ rightCode)

theorem eval_bindings (w : Frame) :
    bindings.eval (Fin.cases (frameCode w) Fin.elim0) =
      pair (listCode id w.reps) (listCode id w.nums) := by
  simp only [bindings, frameCode, app₁, eval_rightCode, unpair_pair]

def objectAt : Program 2 :=
  getDefault.apply₂ (leftCode.apply₁ (bindings.apply₁ (.proj 0))) (.proj 1)

def numberAt : Program 2 :=
  numberValue.apply₂ (.proj 1) (rightCode.apply₁ (bindings.apply₁ (.proj 0)))

theorem eval_objectAt (w : Frame) (i : Nat) :
    objectAt.eval (two (frameCode w) i) = w.rep i := by
  simp only [objectAt, app₁, app₂, project, first₂, last₂, eval_bindings, eval_leftCode,
    unpair_pair, eval_getDefault, Frame.rep]

theorem eval_numberAt (w : Frame) (t : Num) :
    numberAt.eval (two (frameCode w) t.code) = t.eval w.nums := by
  simp only [numberAt, app₁, app₂, project, first₂, last₂, eval_bindings, eval_rightCode,
    unpair_pair, eval_numberValue]

end TimeTravelZF.Aux.Replay.Numeric
