import TimeTravelZF.SetCodes
import TimeTravelZF.ReplayCall
import TimeTravelZF.CarryProgram

/-! Numerical transport of replay evidence. The executable return address retains
the instruction and its parameters. The expected formula and the types assigned
to slots belong to the typing judgment. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Coding Stopping Game

def kindCode : EntryKind → Nat
  | .positive => 0
  | .regularity => 1
  | .minimum => 2
  | .trigger .left C => node 3 C.code
  | .trigger .right C => node 4 C.code
  | .trigger (.collectAt a) C => node 5 (pair a C.code)

def frameCode (w : Frame) :=
  pair (kindCode w.kind) (pair w.code (pair (listCode id w.data)
    (pair (listCode id w.reps) (listCode id w.nums))))

def evidenceCode : Evidence → Nat
  | .atom => node 0 0
  | .slots xs => node 1 (listCode id xs)
  | .pair a b => node 2 (pair (evidenceCode a) (evidenceCode b))
  | .witness v a => node 3 (pair v (evidenceCode a))
  | .number n a => node 4 (pair n (evidenceCode a))
  | .seal y t a j e => node 5 (pair y (pair t (pair a (pair j (evidenceCode e)))))
  | .saved y t w deps => node 6 (pair y (pair t (pair (frameCode w)
      (listCode id (deps.map fun p => evidenceCode p.2)))))

termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try omega
  rename_i hp
  have h := List.sizeOf_lt_of_mem hp
  cases p
  simp only [Prod.mk.sizeOf_spec] at h
  simp only
  omega

def slotsCode (xs : Slots) := listCode id (xs.map fun p => evidenceCode p.2)

theorem slots_cons (A : Body) (e : Evidence) (xs : Slots) :
    slotsCode ((A,e) :: xs) = node (evidenceCode e) (slotsCode xs) := rfl

theorem saved_code (y t : Nat) (w : Frame) (xs : Slots) :
    evidenceCode (.saved y t w xs) =
      node 6 (pair y (pair t (pair (frameCode w) (slotsCode xs)))) := by
  rw [evidenceCode, slotsCode]

private def transportStep : Program 3 :=
  let i : Program 3 := .proj 0
  let k : Program 3 := .proj 2
  let tag := leftCode.apply₁ (pred.apply₁ i)
  let p := rightCode.apply₁ (pred.apply₁ i)
  let x := leftCode.apply₁ p
  let y := rightCode.apply₁ p
  let get := fun v => readTable.apply₃ i (.proj 1) v
  let inc := fun v => add.apply₂ k v
  let both := pairCode.apply₂ (inc x)
    (pairCode.apply₂ (inc (leftCode.apply₁ y)) (rightCode.apply₁ y))
  nodeCode.apply₂ tag (ifLt tag (constNat 3 1) p
    (ifLt tag (constNat 3 2) (shiftSlots.apply₂ p k)
      (ifLt tag (constNat 3 3) (pairCode.apply₂ (get x) (get y))
        (ifLt tag (constNat 3 4) (pairCode.apply₂ (inc x) (get y))
          (ifLt tag (constNat 3 5) (pairCode.apply₂ x (get y)) both)))))

def sendCode : Program 2 := paramCourse transportStep

private theorem send_node (tag p k : Nat) :
    sendCode.eval (two (node tag p) k) =
      let x := (unpair p).1
      let y := (unpair p).2
      let get := fun v => sendCode.eval (two v k)
      node tag (if tag < 1 then p
        else if tag < 2 then shiftSlots.eval (two p k)
        else if tag < 3 then pair (get x) (get y)
        else if tag < 4 then pair (k+x) (get y)
        else if tag < 5 then pair x (get y)
        else pair (k+x) (pair (k+(unpair y).1) (unpair y).2)) := by
  have hx := Nat.lt_of_le_of_lt (unpair_fst_le p) (right_lt_node tag p)
  have hy := Nat.lt_of_le_of_lt (unpair_snd_le p) (right_lt_node tag p)
  unfold sendCode
  rw [eval_paramCourse]
  conv => lhs; arg 1; unfold transportStep
  simp only [app₁, app₂, app₃, project, first₃, second₃, last₃, eval_pred,
    show node tag p - 1 = pair tag p from rfl, eval_leftCode, eval_rightCode,
    unpair_pair, eval_ifLt, eval_constNat, eval_add, eval_pairCode, eval_nodeCode,
    eval_readTable_param transportStep k hx, eval_readTable_param transportStep k hy]

/-- The two external coordinates move even when the payload must stay frozen. -/
theorem eval_sendCode (k : Nat) (e : Evidence) :
    sendCode.eval (two (evidenceCode e) k) = evidenceCode (e.send (k + ·)) := by
  cases e with
  | atom => simp [Evidence.send, evidenceCode, send_node]
  | slots xs => simp [Evidence.send, evidenceCode, send_node, eval_shiftSlots]
  | pair a b => simp [Evidence.send, evidenceCode, send_node, unpair_pair,
      eval_sendCode k a, eval_sendCode k b]
  | witness v a => simp [Evidence.send, evidenceCode, send_node, unpair_pair, eval_sendCode k a]
  | number n a => simp [Evidence.send, evidenceCode, send_node, unpair_pair, eval_sendCode k a]
  | «seal» y t a j e => simp [Evidence.send, evidenceCode, send_node, unpair_pair]
  | saved y t w deps => simp [Evidence.send, saved_code, send_node, unpair_pair]
termination_by structural e

def sendSlots : Program 2 := Lists.transform sendCode

theorem eval_sendSlots (k : Nat) (s : State) (xs : Slots) :
    sendSlots.eval (two (slotsCode xs) k) = slotsCode (moveSlots s (k + ·) xs) := by
  have h := Lists.eval_transform sendCode id id (fun e => sendCode.eval (two e k)) k
    (fun _ => rfl) (xs.map fun p => evidenceCode p.2)
  simpa only [sendSlots, slotsCode, moveSlots, List.map_map, Function.comp_def, eval_sendCode] using h

theorem slots_id (s : State) (xs : Slots) :
    slotsCode (moveSlots s id xs) = slotsCode xs := by
  have hid (e : Evidence) : e.send id = e := by
    induction e using Evidence.send.induct <;> simp_all [Evidence.send]
  simp only [slotsCode, moveSlots, List.map_map, Function.comp_def, hid]

end TimeTravelZF.Aux.Replay.Numeric
