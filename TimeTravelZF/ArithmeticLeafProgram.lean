import TimeTravelZF.GraphProgram

/-! An arithmetic leaf needs the syntax of its target as well as the
value of its witness. Entering a number binder shifts the variable
indices in the old terms but leaves the caller's environment intact. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

private def liftStep : Program 2 :=
  let i : Program 2 := .proj 0
  let k := tagP i
  let p := bodyP i
  let get := fun x => readTable.apply₃ i (.proj 1) x
  let test := fun j => ifLt k (constNat 2 j)
  nodeCode.apply₂ k (test 1 (add.apply₂ p (constNat 2 1))
    (test 2 p (test 3 (get p)
      (pairCode.apply₂ (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p))))))

def liftNumber := course liftStep

private theorem lift_node (k p : Nat) :
    liftNumber.eval (Fin.cases (node k p) Fin.elim0) =
      let get := fun v => liftNumber.eval (Fin.cases v Fin.elim0)
      node k (if k < 1 then p+1 else if k < 2 then p else if k < 3 then get p
        else pair (get (unpair p).1) (get (unpair p).2)) := by
  have hp := right_lt_node k p
  have hl := Nat.lt_of_le_of_lt (unpair_fst_le p) hp
  have hr := Nat.lt_of_le_of_lt (unpair_snd_le p) hp
  unfold liftNumber
  rw [eval_course]
  conv => lhs; arg 1; unfold liftStep
  simp only [eval_ifLt, eval_tagP, eval_bodyP, app₁, app₂, app₃, project, first₂,
    last₂, tag_node, body_node, eval_leftCode, eval_rightCode, eval_constNat, eval_add,
    eval_pairCode, eval_nodeCode, eval_readTable liftStep hp, eval_readTable liftStep hl,
    eval_readTable liftStep hr]

theorem eval_liftNumber (a : Num) :
    liftNumber.eval (Fin.cases a.code Fin.elim0) = (subTerm nextVar a).code := by
  induction a <;> simp [Signed.Term.code, lift_node, subTerm, nextVar, *]

def arithmeticArgs : Program 3 :=
  let op : Program 3 := .proj 0
  let w := leftCode.apply₁ (.proj 2 : Program 3)
  let read := fun a => readSlot.apply₃ (.proj 1) (rightCode.apply₁ (.proj 2)) a
  let mk := fun a b : Program 3 => pairCode.apply₂ a b
  let send := fun a e => mk (read (fixed 8 a)) e
  let z := constNat 3 0
  let atom := fixed 0 z
  let witness := fun n => fixed 4 (mk n atom)
  let one := fixed 2 (fixed 0 z)
  let val := fun a => numberAt.apply₂ w a
  let lift := fun a => liftNumber.apply₁ a
  let p := bodyP op
  let a := leftCode.apply₁ p
  let b := rightCode.apply₁ p
  let row := send (fixed 5 b) (read (fixed 5 (mk a (rightCode.apply₁ b))))
  let casesP := ifZero.apply₃ (val p) (send (fixed 6 (mk p (fixed 1 z))) atom)
    (send (fixed 11 (fixed 6 (mk (lift p) one))) (witness (pred.apply₁ (val p))))
  let gapP := fixed 11 (fixed 6 (mk (fixed 3 (mk (lift a) one)) (lift b)))
  let diff := pred.apply₁ (sub.apply₂ (val b) (val a))
  let test := fun i => ifLt (tagP op) (constNat 3 i)
  test 29 (send (fixed 6 p) atom) (test 30 row
    (test 31 casesP (test 32 (send gapP (witness diff)) (send (fixed 7 p) atom))))

private theorem arithmetic_eq (op g w xs : Nat) :
    arithmeticArgs.eval (three op g (pair w xs)) =
      let read := fun a => readSlot.eval (three g xs a)
      let send := fun a e => pair (read (node 8 a)) e
      let atom := node 0 0
      let witness := fun n => node 4 (pair n atom)
      let one := node 2 (node 0 0)
      let val := fun a => numberAt.eval (two w a)
      let lift := fun a => liftNumber.eval (Fin.cases a Fin.elim0)
      let p := body op
      let a := (unpair p).1
      let b := (unpair p).2
      if tag op < 29 then send (node 6 p) atom
      else if tag op < 30 then send (node 5 b) (read (node 5 (pair a (unpair b).2)))
      else if tag op < 31 then
        if val p = 0 then send (node 6 (pair p (node 1 0))) atom
        else send (node 11 (node 6 (pair (lift p) one))) (witness (val p - 1))
      else if tag op < 32 then
        send (node 11 (node 6 (pair (node 3 (pair (lift a) one)) (lift b))))
          (witness (val b - val a - 1))
      else send (node 7 p) atom := by
  simp only [arithmeticArgs, fixed, eval_ifLt, eval_tagP, eval_bodyP, app₁, app₂, app₃,
    project, first₃, second₃, last₃, eval_leftCode, eval_rightCode, unpair_pair,
    eval_constNat, eval_nodeCode, eval_pairCode, eval_ifZero, eval_pred, eval_sub]

theorem arithmetic_supplies {t : Tree} {Γ : Ctx} {xs : Slots} {N : Nat} {s : State}
    {w : Frame} {c : Resumption} (h : numericCall N s Γ xs w t = some c) :
    Supplies arithmeticArgs t Γ w xs N s c := by
  cases t <;> simp only [numericCall, callWith, bind, Option.bind_eq_some_iff] at h <;>
    try contradiction
  case calculate | readGap =>
    obtain ⟨d,hd,hc⟩ := h
    refine ⟨d.2,.atom,?_,hc⟩
    have hit := eval_readSlot hd
    simp only [formulaCode] at hit
    simp [leafInput, arithmetic_eq, instruction, tag_node, body_node, hit, evidenceCode]
  case rowEq =>
    obtain ⟨a,ha,d,hd,hc⟩ := h
    refine ⟨d.2,a.2,?_,hc⟩
    have hit := eval_readSlot hd
    have value := eval_readSlot ha
    simp only [formulaCode] at hit value
    simp [leafInput, arithmetic_eq, instruction, tag_node, body_node, hit, value]
  case predCases a =>
    cases eq : a.eval w.nums with
    | zero =>
      rw [eq] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨d,hd,hc⟩ := h
      refine ⟨d.2,.atom,?_,hc⟩
      have hit := eval_readSlot hd
      simp only [formulaCode, Signed.Term.code] at hit
      simp [leafInput, arithmetic_eq, instruction, tag_node, body_node, eval_numberAt,
        eq, hit, evidenceCode]
    | succ n =>
      rw [eq] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨d,hd,hc⟩ := h
      refine ⟨d.2,.number n .atom,?_,hc⟩
      have hit := eval_readSlot hd
      simp only [predFormula, formulaCode, Signed.Term.code] at hit
      simp [leafInput, arithmetic_eq, instruction, tag_node, body_node, eval_numberAt,
        eq, eval_liftNumber, hit, evidenceCode]
  case makeGap a b =>
    obtain ⟨d,hd,hc⟩ := h
    refine ⟨d.2,.number (b.eval w.nums - a.eval w.nums - 1) .atom,?_,hc⟩
    have hit := eval_readSlot hd
    simp only [gap, formulaCode, Signed.Term.code] at hit
    simp [leafInput, arithmetic_eq, instruction, tag_node, body_node, eval_numberAt,
      eval_liftNumber, hit, evidenceCode]

theorem arithmetic_block {P : List Site} {N : Nat} {z u : Config} {batch : List Move}
    (ht : OnRoute .numeric z) (out : block handler P N z = some u)
    (ext : u.history = z.history ++ batch) :
    (leafCode arithmeticArgs).eval (three N (rows P) (pack z.history z.board (annotation z))) =
      pair (tape batch) (annotation u) := by
  refine leaf_block (show Route.numeric ≠ .other by intro h; cases h) ?_ ht out ext
  intro P N s moves t Γ w xs pc o hr ho
  simp only [direct, hr, Option.bind_eq_some_iff] at ho
  obtain ⟨c,hc,hd⟩ := ho
  exact ⟨c,arithmetic_supplies hc,hd⟩

end TimeTravelZF.Aux.Replay.Numeric
