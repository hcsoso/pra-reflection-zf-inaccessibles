import TimeTravelZF.ArithmeticLeafProgram

/-! A row certificate records an ordered chain of actual slots. Recover
its level from the tail length. For a smaller row keep the suffix starting
at the witness and use that same suffix in both parts of the reply. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def rowValue (strict : Bool) : Program 1 :=
  let chain := bodyP (bodyP (.proj 0 : Program 1))
  let level := Lists.size.apply₁ (bodyP chain)
  let proof := fixed 1 chain
  let both := fixed 2 (pairCode.apply₂ (fixed 0 (constNat 1 0)) proof)
  fixed 4 (pairCode.apply₂ level (if strict then both else proof))

theorem eval_rowValue {strict : Bool} {e v : Evidence} (h : rowRead strict e = some v) :
    (rowValue strict).eval (Fin.cases (evidenceCode e) Fin.elim0) = evidenceCode v := by
  cases e <;> try contradiction
  case slots xs =>
    rcases xs with _ | ⟨a, _ | ⟨i,xs⟩⟩ <;> try contradiction
    cases strict <;> cases h <;>
      simp only [rowValue, fixed, app₁, app₂, eval_pairCode, eval_nodeCode, eval_constNat,
        eval_bodyP, project, Fin.cases_zero, evidenceCode, listCode_cons, body_node,
        Lists.eval_size, Bool.false_eq_true, ↓reduceIte]

def smallerValue : Program 2 :=
  let chain := bodyP (.proj 1 : Program 2)
  let trail := bodyP chain
  let idx := pred.apply₁ (sub.apply₂ (Lists.size.apply₁ trail) (.proj 0))
  let suffix := Lists.drop.apply₂ idx trail
  let full := fixed 1 (nodeCode.apply₂ (tagP chain) suffix)
  let both := fixed 2 (pairCode.apply₂ full (fixed 1 suffix))
  fixed 3 (pairCode.apply₂ (tagP suffix) both)

theorem eval_smallerValue {k : Nat} {e v : Evidence} (h : smaller k e = some v) :
    smallerValue.eval (two k (evidenceCode e)) = evidenceCode v := by
  cases e <;> try contradiction
  case slots chain =>
    cases chain with
    | nil => contradiction
    | cons i xs =>
      cases eq : xs.drop (xs.length-k-1) with
      | nil => simp [smaller,eq] at h
      | cons j ys =>
        simp [smaller,eq] at h
        subst v
        simp only [smallerValue, fixed, app₁, app₂, project, first₂, last₂, eval_tagP,
          eval_bodyP, evidenceCode, listCode_cons, id_eq, tag_node, body_node, Lists.eval_size,
          eval_pred, eval_sub, Lists.eval_drop, eq, eval_pairCode, eval_nodeCode, eval_constNat]

def rowArgs : Program 3 :=
  let op : Program 3 := .proj 0
  let w := leftCode.apply₁ (.proj 2 : Program 3)
  let read := fun a => readSlot.apply₃ (.proj 1) (rightCode.apply₁ (.proj 2)) a
  let mk := fun a b : Program 3 => pairCode.apply₂ a b
  let send := fun a e => mk (read (fixed 8 a)) e
  let mem := fun a b => fixed 1 (mk a b)
  let row := fun a b => fixed 5 (mk a b)
  let conj := fun a b => fixed 9 (mk a b)
  let z := constNat 3 0
  let var := fixed 0 z
  let p := bodyP op
  let x := leftCode.apply₁ p
  let rest := rightCode.apply₁ p
  let y := leftCode.apply₁ rest
  let a := rightCode.apply₁ rest
  let bank := send (fixed 11 (row var rest)) ((rowValue false).apply₁ (read (mem rest x)))
  let bound := fixed 7 (mk var (liftNumber.apply₁ a))
  let down := send (fixed 11 (conj bound (row var y))) ((rowValue true).apply₁ (read (mem y x)))
  let target := fixed 10 (conj (mem z (add.apply₂ x (constNat 3 1))) (row a z))
  let up := send target (smallerValue.apply₂ (numberAt.apply₂ w a) (read (row y x)))
  ifLt (tagP op) (constNat 3 23) bank (ifLt (tagP op) (constNat 3 25) down up)

private theorem row_eq (op g w xs : Nat) :
    rowArgs.eval (three op g (pair w xs)) =
      let read := fun a => readSlot.eval (three g xs a)
      let send := fun a e => pair (read (node 8 a)) e
      let mem := fun a b => node 1 (pair a b)
      let row := fun a b => node 5 (pair a b)
      let conj := fun a b => node 9 (pair a b)
      let var := node 0 0
      let p := body op
      let x := (unpair p).1
      let rest := (unpair p).2
      let y := (unpair rest).1
      let a := (unpair rest).2
      let bound := node 7 (pair var (liftNumber.eval (Fin.cases a Fin.elim0)))
      if tag op < 23 then send (node 11 (row var rest))
        ((rowValue false).eval (Fin.cases (read (mem rest x)) Fin.elim0))
      else if tag op < 25 then send (node 11 (conj bound (row var y)))
        ((rowValue true).eval (Fin.cases (read (mem y x)) Fin.elim0))
      else send (node 10 (conj (mem 0 (x+1)) (row a 0)))
        (smallerValue.eval (two (numberAt.eval (two w a)) (read (row y x)))) := by
  simp only [rowArgs, fixed, eval_ifLt, eval_tagP, eval_bodyP, app₁, app₂, app₃, project,
    first₃, second₃, last₃, eval_leftCode, eval_rightCode, unpair_pair, eval_constNat,
    eval_nodeCode, eval_pairCode, eval_add]

theorem row_supplies {t : Tree} {Γ : Ctx} {xs : Slots} {N : Nat} {s : State}
    {w : Frame} {c : Resumption} (h : rowCall N s Γ xs w t = some c) :
    Supplies rowArgs t Γ w xs N s c := by
  cases t <;> simp only [rowCall, callWith, bind, Option.bind_eq_some_iff] at h <;>
    try contradiction
  all_goals
    obtain ⟨a,ha,v,hv,d,hd,hc⟩ := h
    refine ⟨d.2,v,?_,hc⟩
    have hit := eval_readSlot hd
    have value := eval_readSlot ha
  case bankMember =>
    simp only [formulaCode, Signed.Term.code] at hit value
    simp [leafInput, row_eq, instruction, tag_node, body_node, hit, value, eval_rowValue hv]
  case rowDown =>
    simp only [lowerRow, formulaCode, Signed.Term.code] at hit value
    simp [leafInput, row_eq, instruction, tag_node, body_node, hit, value, eval_liftNumber,
      eval_rowValue hv]
  case rowUp =>
    simp only [supply, formulaCode] at hit value
    simp [leafInput, row_eq, instruction, tag_node, body_node, hit, value, eval_numberAt,
      eval_smallerValue hv]

theorem row_block {P : List Site} {N : Nat} {z u : Config} {batch : List Move}
    (ht : OnRoute .row z) (out : block handler P N z = some u)
    (ext : u.history = z.history ++ batch) :
    (leafCode rowArgs).eval (three N (rows P) (pack z.history z.board (annotation z))) =
      pair (tape batch) (annotation u) := by
  refine leaf_block (show Route.row ≠ .other by intro h; cases h) ?_ ht out ext
  intro P N s moves t Γ w xs pc o hr ho
  simp only [direct, hr, Option.bind_eq_some_iff] at ho
  obtain ⟨c,hc,hd⟩ := ho
  exact ⟨c,row_supplies hc,hd⟩

end TimeTravelZF.Aux.Replay.Numeric
