import TimeTravelZF.ReturnProgram

/-! The regularity offer uses the last unit of the current budget to
pin the proposed member. The two saved roofs must be addressed relative
to the width *after* these padding draws. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.RegularPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

def budgetP : Program 1 :=
  leftCode.apply₁ (rightCode.apply₁ (rightCode.apply₁ rightCode))

theorem eval_budgetP (s : State) :
    budgetP.eval (Fin.cases s.code Fin.elim0) = s.now.budget := by
  simp only [budgetP, app₁, State.code, Board.code, eval_leftCode, eval_rightCode, unpair_pair]

def copies : Program 2 := .recNat (.zero 1) (cons (.proj 2) (.proj 1))

theorem eval_copies (n : Nat) (m : Move) :
    copies.eval (two n m.code) = tape (List.replicate n m) := by
  have eq (k : Nat) : copies.eval (two k m.code) = listCode Move.code (List.replicate k m) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change nodeCode.eval (two m.code (copies.eval (two k m.code))) = _
      rw [ih, eval_nodeCode, List.replicate_succ, listCode_cons]
  rw [eq, tape, List.reverse_replicate]

private theorem one_width {N x : Nat} {s u : State} (h : draw N s x 1 = some u) :
    u.now.dots.length = s.now.dots.length + 2 := by
  have e := width_step (m := .draw x 1) (N := N) (s := s) (u := u) h 0
  simpa only [growth, nextSlot, id_eq, Nat.add_zero] using e

private theorem copies_width {N x k : Nat} {s u : State}
    (h : run N s (List.replicate k (.draw x 1)) = some u) :
    u.now.dots.length = s.now.dots.length + (k+k) := by
  induction k generalizing s with
  | zero => cases h; rfl
  | succ k ih =>
    rw [List.replicate_succ, run] at h
    obtain ⟨b,stepOk,rest⟩ := Option.bind_eq_some_iff.mp h
    rw [ih rest, one_width (x := x) (N := N) (s := s) stepOk]
    omega

theorem padding_width {N x : Nat} {z : Config} {u : State}
    (h : run N z.board (Reg.padding N z x) = some u) :
    let k := z.board.now.budget - 1
    u.now.dots.length = z.board.now.dots.length + (k+k) + 2 := by
  rw [Reg.padding, run_append] at h
  obtain ⟨b,prior,last⟩ := Option.bind_eq_some_iff.mp h
  have stepOk : draw N b x 1 = some u := by simpa [run, step] using last
  rw [one_width stepOk, copies_width prior]

def regularFrame (a x : Program 3) :=
  let z := lit 0
  mk (lit 1) (mk z (mk z (mk (cons a (cons x z)) z)))

theorem eval_regularFrame (a x : Program 3) (ρ : Fin 3 → Nat) :
    (regularFrame a x).eval ρ = frameCode (Reg.frame (a.eval ρ) (x.eval ρ)) := by
  simp only [regularFrame, mk, cons, lit, app₂, eval_constNat, eval_pairCode, eval_nodeCode,
    Reg.frame, frameCode, kindCode, listCode_cons, listCode_nil, id_eq]

def offer : Program 3 :=
  let board := rightCode.apply₁ (.proj 0 : Program 3)
  let a := leftCode.apply₁ (.proj 1 : Program 3)
  let x := rightCode.apply₁ (.proj 1 : Program 3)
  let d := leftCode.apply₁ (.proj 2 : Program 3)
  let m := rightCode.apply₁ (.proj 2 : Program 3)
  let k := pred.apply₁ (budgetP.apply₁ board)
  let pads := copies.apply₂ k (drawP base (lit 1))
  let moves := cons (drawP base (lit 2)) (cons (drawP x (lit 1)) pads)
  let width := inc (add.apply₂ (boardWidth.apply₁ board) (add.apply₂ k k)) 2
  let y := inc width 2
  let data := mk (regularFrame a x) (cons d (cons m (lit 0)))
  let saved := fixed 6 (mk y (mk (inc y 1) data))
  let proof := fixed 3 (mk x (fixed 2 (mk m saved)))
  mk moves (mk d proof)

def offerInput (N : Nat) (z : Config) (a x : Nat) (d m : Evidence) :=
  three (pair (retained N (seed N) z.history 0) z.board.code)
    (pair a x) (pair (evidenceCode d) (evidenceCode m))

private theorem offer_eq (s : State) (b a x d m : Nat) :
    offer.eval (three (pair b s.code) (pair a x) (pair d m)) =
      let k := s.now.budget-1
      let y := s.now.dots.length + (k+k) + 2 + 2
      let moves := node (Move.draw b 2).code (node (Move.draw x 1).code
        (tape (List.replicate k (.draw b 1))))
      let data := pair (frameCode (Reg.frame a x)) (node d (node m 0))
      let save := node 6 (pair y (pair (y+1) data))
      pair moves (pair d (node 3 (pair x (node 2 (pair m save))))) := by
  have copiesEq (k : Nat) : copies.eval (two k (node 0 (pair b 1))) =
      tape (List.replicate k (.draw b 1)) := eval_copies k (.draw b 1)
  simp only [offer, base, lit, inc, mk, cons, fixed, drawP, app₁, app₂, project, first₃,
    second₃, last₃, eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_pred,
    eval_regularFrame, eval_budgetP, eval_boardWidth, eval_add, eval_pairCode, eval_nodeCode,
    copiesEq, Move.code]

theorem eval_offer {N x : Nat} {z : Config} {s : State} (a : Nat) (d m : Evidence)
    (h : run N z.board (Reg.padding N z x) = some s) :
    offer.eval (offerInput N z a x d m) =
      let b := retained N (seed N) z.history 0
      request (Reg.padding N z x ++ [.draw b 2]) d
        (.witness x (.pair m (denial N s b (Reg.frame a x) (Reg.stash s a x d m)))) := by
  rw [offerInput, offer_eq]
  dsimp only
  rw [request, tape_snoc, Reg.padding, tape_snoc, evidenceCode, evidenceCode,
    denial, saved_code, slots_id, Reg.stash, slots_cons, slots_cons, padding_width h]
  rfl

theorem attempt_block {N a x : Nat} {P : List Site} {z u : Config} {d m : Evidence}
    {batch : List Move} (out : Reg.attempt P N z a x d m = some u)
    (ext : u.history = z.history ++ batch) :
    afterCode.eval (three N (pair (rows P) (z.board.code+1))
      (offer.eval (offerInput N z a x d m))) = pair (tape batch) (annotation u) := by
  simp only [Reg.attempt, Reg.propose, bind, Option.bind_eq_some_iff, send_same] at out
  obtain ⟨s,hs,⟨c,⟨b,hb,cc⟩,done⟩⟩ := out
  rw [eval_offer a d m hs]
  refine resume_after ?_ cc done ext
  rw [run_append, hs, Option.bind_some, run, step, hb]
  rfl

end TimeTravelZF.Aux.Replay.Numeric.RegularPlan
