import TimeTravelZF.LeafProgram

/-! The seven graph instructions either send atomic evidence or relay
the original evidence verbatim. No graph representative is substituted
for an individual that carries a roof or a paid key. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def graphArgs : Program 3 :=
  let op : Program 3 := .proj 0
  let read := fun a => readSlot.apply₃ (.proj 1) (rightCode.apply₁ (.proj 2)) a
  let mk := fun x y : Program 3 => pairCode.apply₂ x y
  let send := fun a e => mk (read (fixed 8 a)) e
  let atom := fun a => send a (fixed 0 (constNat 3 0))
  let mem := fun a b => fixed 1 (mk a b)
  let p := bodyP op
  let i := leftCode.apply₁ p
  let rest := rightCode.apply₁ p
  let j := leftCode.apply₁ rest
  let k := rightCode.apply₁ rest
  let test := fun n => ifLt (tagP op) (constNat 3 n)
  test 11 (atom (fixed 2 (mk i k)))
    (test 12 (atom (fixed 2 p))
      (test 13 (send (fixed 1 p) (read (fixed 3 rest)))
        (test 14 (send (mem i k) (read (fixed 1 rest)))
          (test 15 (atom (fixed 0 (mk p p)))
            (test 16 (send (mem k i) (read (mem k j))) (atom (fixed 0 rest)))))))

private theorem args_eq (op g w xs : Nat) :
    graphArgs.eval (three op g (pair w xs)) =
      let read := fun a => readSlot.eval (three g xs a)
      let send := fun a e => pair (read (node 8 a)) e
      let atom := fun a => send a (node 0 0)
      let mem := fun a b => node 1 (pair a b)
      let p := body op
      let i := (unpair p).1
      let rest := (unpair p).2
      let j := (unpair rest).1
      let k := (unpair rest).2
      if tag op < 11 then atom (node 2 (pair i k))
      else if tag op < 12 then atom (node 2 p)
      else if tag op < 13 then send (node 1 p) (read (node 3 rest))
      else if tag op < 14 then send (mem i k) (read (node 1 rest))
      else if tag op < 15 then atom (node 0 (pair p p))
      else if tag op < 16 then send (mem k i) (read (mem k j)) else atom (node 0 rest) := by
  simp only [graphArgs, fixed, eval_ifLt, eval_tagP, eval_bodyP, app₁, app₂, app₃,
    project, first₃, second₃, last₃, eval_leftCode, eval_rightCode, unpair_pair,
    eval_constNat, eval_nodeCode, eval_pairCode]

theorem graph_supplies {t : Tree} {Γ : Ctx} {xs : Slots} {N : Nat} {s : State}
    {c : Resumption} (w : Frame) (h : graphCall N s Γ xs t = some c) :
    Supplies graphArgs t Γ w xs N s c := by
  cases t <;> simp only [graphCall, relay, callWith, bind, Option.bind_eq_some_iff] at h <;>
    try contradiction
  case trans | edge | refl | eqCoord =>
    obtain ⟨d,hd,hc⟩ := h
    refine ⟨d.2,.atom,?_,hc⟩
    have hit := eval_readSlot hd
    simp only [formulaCode] at hit
    simp [leafInput, args_eq, instruction, tag_node, body_node, hit, evidenceCode]
  case cover | eqMember | eqContainer =>
    obtain ⟨a,ha,d,hd,hc⟩ := h
    refine ⟨d.2,a.2,?_,hc⟩
    have hit := eval_readSlot hd
    have value := eval_readSlot ha
    simp only [formulaCode] at hit value
    simp [leafInput, args_eq, instruction, tag_node, body_node, hit, value]

theorem graph_block {P : List Site} {N : Nat} {z u : Config} {batch : List Move}
    (ht : OnRoute .graph z) (out : block handler P N z = some u)
    (ext : u.history = z.history ++ batch) :
    (leafCode graphArgs).eval (three N (rows P) (pack z.history z.board (annotation z))) =
      pair (tape batch) (annotation u) := by
  refine leaf_block (show Route.graph ≠ .other by intro h; cases h) ?_ ht out ext
  intro P N s moves t Γ w xs pc o hr ho
  simp only [direct, hr, Option.bind_eq_some_iff] at ho
  obtain ⟨c,hc,hd⟩ := ho
  exact ⟨c,graph_supplies w hc,hd⟩

end TimeTravelZF.Aux.Replay.Numeric
