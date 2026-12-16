import TimeTravelZF.RegularPlan

/-! The first offer reads the two proofs from the source context. A
challenge replaces the old member with the actual new witness and
retains the original set and denial. Both feed the same offer program. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.RegularPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

def args (a x : Nat) (d m : Evidence) :=
  pair (pair a x) (pair (evidenceCode d) (evidenceCode m))

def initialArgs : Program 1 :=
  let info := rightCode.apply₁ (tagP (tagP leftCode))
  let p := bodyP (leftCode.apply₁ info)
  let x := leftCode.apply₁ p
  let a := rightCode.apply₁ p
  let mk := fun b c : Program 1 => pairCode.apply₂ b c
  let read := fun f => readSlot.apply₃ (rightCode.apply₁ info) (rightCode.apply₁ rightCode) f
  let obj := fun i => objectAt.apply₂ (leftCode.apply₁ rightCode) i
  let succP := fun i => add.apply₂ i (constNat 1 1)
  let member := fun i => fixed 1 (mk (constNat 1 0) i)
  let overlap := fixed 10 (fixed 9 (mk (member (succP (succP a))) (member (constNat 1 1))))
  let target := fixed 10 (fixed 9 (mk (member (succP a)) (fixed 8 overlap)))
  mk (mk (obj a) (obj x)) (mk (read (fixed 8 target)) (read (fixed 1 p)))

theorem eval_initialArgs (w : Frame) (pc : Nat) {x a : Nat} {Γ : Ctx} {xs : Slots}
    {B C : Body} {d m : Evidence} (hm : xs[slot (.mem x a) Γ]? = some (B,m))
    (hd : xs[slot (minimal a).neg Γ]? = some (C,d)) :
    initialArgs.eval (Fin.cases (controlCode address (.proof (.regular x a) Γ w xs pc)) Fin.elim0) =
      args (w.rep a) (w.rep x) d m := by
  have h := eval_readSlot hm
  have k := eval_readSlot hd
  simp only [minimal, rawOverlap, formulaCode] at h k
  simp only [initialArgs, args, controlCode, address, instruction, cell, fixed, app₁, app₂,
    app₃, eval_bodyP, eval_tagP, eval_leftCode, eval_rightCode, unpair_pair, tag_node,
    body_node, eval_pairCode, eval_nodeCode, eval_constNat, eval_add, eval_objectAt, h, k]

def renewedArgs : Program 1 :=
  let a := objectAt.apply₂ (leftCode.apply₁ rightCode) (constNat 1 0)
  let xs := rightCode.apply₁ rightCode
  let value := bodyP (tagP xs)
  let y := leftCode.apply₁ value
  let m := leftCode.apply₁ (bodyP (rightCode.apply₁ value))
  let d := tagP (bodyP xs)
  pairCode.apply₂ (pairCode.apply₂ a y) (pairCode.apply₂ d m)

theorem eval_renewedArgs (w : Frame) {a x : Nat} (hr : w.reps = [a,x])
    (B C : Body) (y : Nat) (m e d : Evidence) (tail : Body × Evidence) :
    renewedArgs.eval (Fin.cases (controlCode address
      (.special w [(B,.witness y (.pair m e)),(C,d),tail])) Fin.elim0) = args a y d m := by
  simp only [renewedArgs, args, controlCode, slots_cons, app₁, app₂, eval_tagP, eval_bodyP,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, eval_constNat, eval_objectAt,
    ReturnPlan.first_rep hr, evidenceCode, tag_node, body_node]

private def useWith (select : Program 1) (baseP : Program 2) (offerP finishP : Program 3) :
    Program 3 :=
  let z : Program 3 := .proj 2
  let board := leftCode.apply₁ (rightCode.apply₁ z)
  let s := pred.apply₁ board
  let b := baseP.apply₂ s (leftCode.apply₁ z)
  let data := select.apply₁ (rightCode.apply₁ (rightCode.apply₁ z))
  let q := offerP.apply₃ (mk b s) (leftCode.apply₁ data) (rightCode.apply₁ data)
  finishP.apply₃ (.proj 0) (mk (.proj 1) board) q

def useArgs (select : Program 1) := useWith select retainedBase offer afterCode

private theorem eval_useWith (select : Program 1) (baseP : Program 2) (offerP finishP : Program 3)
    (N p s h c : Nat) :
    (useWith select baseP offerP finishP).eval (three N p (pair h (pair (s+1) c))) =
      let data := unpair (select.eval (Fin.cases c Fin.elim0))
      finishP.eval (three N (pair p (s+1)) (offerP.eval
        (three (pair (baseP.eval (two s h)) s) data.1 data.2))) := by
  simp only [useWith, mk, app₁, app₂, app₃, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pred, Nat.add_sub_cancel, eval_pairCode]

variable {N pc x a : Nat} {P : List Site} {z u : Config} {batch : List Move}
  {w : Frame} {Γ : Ctx} {xs : Slots}

theorem use_correct {select : Program 1} {m d : Evidence}
    (ok : run N (seed N) z.history = some z.board)
    (data : select.eval (Fin.cases (annotation z) Fin.elim0) = args a x d m)
    (out : Reg.attempt P N z a x d m = some u) (ext : u.history = z.history ++ batch) :
    (useArgs select).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  rw [useArgs, inputs, pack, eval_useWith]
  simp only [data, args, unpair_pair, eval_retainedBase ok]
  exact attempt_block out ext

theorem start_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof (.regular x a) Γ w xs pc)
    (out : Reg.start P N z Γ w xs x a = some u) (ext : u.history = z.history ++ batch) :
    (useArgs initialArgs).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [Reg.start, bind, Option.bind_eq_some_iff] at out
  obtain ⟨⟨B,m⟩,hm,⟨C,d⟩,hd,exec⟩ := out
  refine use_correct ok ?_ exec ext
  rw [annotation, hc]
  exact eval_initialArgs w pc hm hd

theorem again_block (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .special w xs)
    (out : Reg.again P N z w xs = some u) (ext : u.history = z.history ++ batch) :
    (useArgs renewedArgs).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  unfold Reg.again at out
  split at out <;> try contradiction
  rename_i a x hr
  split at out <;> try contradiction
  refine use_correct ok ?_ out ext
  rw [annotation, hc]
  exact eval_renewedArgs w hr _ _ _ _ _ _ _

end TimeTravelZF.Aux.Replay.Numeric.RegularPlan
