import TimeTravelZF.RetainedProgram

/-! The four structural instructions use the same single draw. Their
control changes depend only on the current instruction and saved inputs. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def Structural : Tree → Prop
  | .keep .. | .unpack .. | .witness .. | .witnessN .. => True
  | _ => False

def extendFrame (num : Bool) : Program 2 :=
  let w : Program 2 := .proj 0
  let v : Program 2 := .proj 1
  let tail := rightCode.apply₁ w
  let data := rightCode.apply₁ tail
  let env := rightCode.apply₁ data
  let a := leftCode.apply₁ env
  let b := rightCode.apply₁ env
  let mk := fun x y : Program 2 => pairCode.apply₂ x y
  let next := if num then mk a (nodeCode.apply₂ v b) else mk (nodeCode.apply₂ v a) b
  mk (leftCode.apply₁ w) (mk (leftCode.apply₁ tail) (mk (leftCode.apply₁ data) next))

theorem extend_object (w : Frame) (v : Nat) :
    (extendFrame false).eval (two (frameCode w) v) = frameCode (w.objCons v) := by
  simp only [extendFrame, Frame.objCons, frameCode, Bool.false_eq_true, ↓reduceIte, app₁, app₂,
    project, first₂, last₂, eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode,
    eval_nodeCode, listCode_cons, id_eq]

theorem extend_number (w : Frame) (v : Nat) :
    (extendFrame true).eval (two (frameCode w) v) = frameCode (w.numCons v) := by
  simp only [extendFrame, Frame.numCons, frameCode, ↓reduceIte, app₁, app₂, project, first₂,
    last₂, eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, eval_nodeCode,
    listCode_cons, id_eq]

private def structuralData (op g w xs : Nat) :=
  let p := body op
  let openAt := fun k => unpair (body (readSlot.eval (three g xs (node k p))))
  let addWitness := fun num k =>
    let v := openAt k
    pair ((extendFrame num).eval (two w v.1)) (node v.2 xs)
  if tag op < 2 then pair w (selectSlots.eval (three g p xs))
  else if tag op < 4 then pair w (node (openAt 9).1 (node (openAt 9).2 xs))
  else if tag op < 7 then addWitness false 10 else addWitness true 11

def structuralControl : Program 1 :=
  let i := tagP leftCode
  let metaData := rightCode.apply₁ (tagP i)
  let op := leftCode.apply₁ metaData
  let g := rightCode.apply₁ metaData
  let w := leftCode.apply₁ rightCode
  let xs := rightCode.apply₁ rightCode
  let p := bodyP op
  let openAt := fun k => bodyP (readSlot.apply₃ g xs (fixed k p))
  let addWitness := fun num k =>
    let v := openAt k
    pairCode.apply₂ ((extendFrame num).apply₂ w (leftCode.apply₁ v))
      (nodeCode.apply₂ (rightCode.apply₁ v) xs)
  let keep := pairCode.apply₂ w (selectSlots.apply₃ g p xs)
  let both := pairCode.apply₂ w (nodeCode.apply₂ (leftCode.apply₁ (openAt 9))
    (nodeCode.apply₂ (rightCode.apply₁ (openAt 9)) xs))
  let test := fun k => ifLt (tagP op) (constNat 1 k)
  let out := test 2 keep (test 4 both (test 7 (addWitness false 10) (addWitness true 11)))
  pairCode.apply₂ (nodeCode.apply₂ (leftCode.apply₁ (bodyP i)) (bodyP leftCode)) out

private theorem structural_cell (op g l pc w xs : Nat) :
    structuralControl.eval (Fin.cases (pair (node (cell 1 op g l 0) pc) (pair w xs)) Fin.elim0) =
      pair (node l pc) (structuralData op g w xs) := by
  simp only [structuralControl, structuralData, eval_ifLt, eval_tagP, eval_bodyP, fixed,
    app₁, app₂, app₃, eval_constNat, eval_leftCode, eval_rightCode, unpair_pair, cell,
    body_node, tag_node, eval_nodeCode, eval_pairCode]

variable {P : List Site} {N pc : Nat} {s : State} {moves : List Move} {t : Tree}
  {Γ : Ctx} {w : Frame} {xs : Slots} {u : Output}

private theorem advance_result (h : Replay.advance N s moves t Γ w xs pc = some u) :
    u.move = padMove N moves ∧ step N s u.move = some u.state ∧
      controlCode address u.next = controlCode address (.proof t Γ w xs pc) := by
  simp only [Replay.advance, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨rfl,hb,by simp only [controlCode, slots_id]⟩

theorem eval_structuralControl (ht : Structural t)
    (h : logical P N s moves t Γ w xs pc = some u) :
    u.move = padMove N moves ∧ step N s u.move = some u.state ∧
    structuralControl.eval (Fin.cases (controlCode address (.proof t Γ w xs pc)) Fin.elim0) =
      controlCode address u.next := by
  cases t <;> simp only [Structural] at ht <;> try contradiction
  case keep Δ l =>
    simp only [logical, Option.bind_eq_some_iff] at h
    obtain ⟨ys,hy,ha⟩ := h
    obtain ⟨hm,hb,hc⟩ := advance_result ha
    refine ⟨hm,hb,?_⟩
    rw [hc]
    simp only [controlCode, address, structural_cell]
    simp [structuralData, instruction, tag_node, body_node, eval_selectSlots hy]
  case unpack A B l =>
    simp only [logical, unpack, bind, Option.bind_eq_some_iff] at h
    obtain ⟨ys,⟨p,hp,hy⟩,ha⟩ := h
    obtain ⟨hm,hb,hc⟩ := advance_result ha
    refine ⟨hm,hb,?_⟩
    rw [hc]
    split at hy <;> try contradiction
    cases Option.some.inj hy
    have hit := eval_readSlot hp
    simp only [formulaCode, evidenceCode] at hit
    simp only [controlCode, address, structural_cell]
    simp [structuralData, instruction, tag_node, body_node, hit, slots_cons]
  case witness A l =>
    simp only [logical, takeObject, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨v,ys⟩,⟨p,hp,hy⟩,ha⟩ := h
    split at hy <;> try contradiction
    cases Option.some.inj hy
    obtain ⟨hm,hb,hc⟩ := advance_result ha
    refine ⟨hm,hb,?_⟩
    rw [hc]
    have hit := eval_readSlot hp
    simp only [formulaCode, evidenceCode] at hit
    simp only [controlCode, address, structural_cell]
    simp [structuralData, instruction, tag_node, body_node, hit, slots_cons, extend_object]
  case witnessN A l =>
    simp only [logical, takeNumber, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨v,ys⟩,⟨p,hp,hy⟩,ha⟩ := h
    split at hy <;> try contradiction
    cases Option.some.inj hy
    obtain ⟨hm,hb,hc⟩ := advance_result ha
    refine ⟨hm,hb,?_⟩
    rw [hc]
    have hit := eval_readSlot hp
    simp only [formulaCode, evidenceCode] at hit
    simp only [controlCode, address, structural_cell]
    simp [structuralData, instruction, tag_node, body_node, hit, slots_cons, extend_number]

end TimeTravelZF.Aux.Replay.Numeric
