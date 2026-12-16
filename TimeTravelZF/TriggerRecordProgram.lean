import TimeTravelZF.MinimumEquations

/-! Insertion and collection save the same type of empty denial. The new
representative is prepended to the old object bindings. Numeric bindings
are reset and the kind records which question can be asked on return. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.TriggerRecord
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

def saveFrame : Program 3 :=
  let w : Program 3 := .proj 0
  let v : Program 3 := .proj 1
  let fields : Program 3 := .proj 2
  let kind := leftCode.apply₁ fields
  let key := rightCode.apply₁ fields
  let reps := leftCode.apply₁ (bindings.apply₁ w)
  Plans.mk kind (Plans.mk key (Plans.mk (lit 0) (Plans.mk (cons v reps) (lit 0))))

theorem eval_saveFrame (w : Frame) (v : Nat) (C : ZF.Formula) (t : Trigger)
    (kind : EntryKind) (k : Nat) :
    saveFrame.eval (three (frameCode w) v (pair (kindCode kind) k)) =
    frameCode (Trigger.frame w v C t kind k []) := by
  simp only [saveFrame, Plans.mk, cons, lit, app₁, app₂, project, first₃, second₃, last₃,
    eval_bindings, eval_leftCode, eval_rightCode, unpair_pair, eval_constNat,
    eval_nodeCode, eval_pairCode]
  rfl

def saveDenial : Program 2 :=
  let y := add.apply₂ (.proj 0) (constNat 2 2)
  let top := add.apply₂ y (constNat 2 1)
  let data := pairCode.apply₂ (.proj 1) (constNat 2 0)
  fixed 6 (pairCode.apply₂ y (pairCode.apply₂ top data))

theorem eval_saveDenial (N : Nat) (s : State) (x : Nat) (w : Frame) :
    saveDenial.eval (two s.now.dots.length (frameCode w)) =
    evidenceCode (denial N s x w []) := by
  simp only [saveDenial, fixed, app₂, project, first₂, last₂, eval_constNat, eval_add,
    eval_nodeCode, eval_pairCode, denial, saved_code]
  rfl

def atWidth (width v kind k : Program 3) : Program 3 :=
  saveDenial.apply₂ width (saveFrame.apply₃ (.proj 0) v (Plans.mk kind k))

theorem eval_atWidth (width v kind k : Program 3) (N : Nat) (s : State) (x : Nat)
    (w : Frame) (C : ZF.Formula) (t : Trigger) (a b : Nat)
    (hw : width.eval (three (frameCode w) a b) = s.now.dots.length)
    (hk : kind.eval (three (frameCode w) a b) = kindCode (.trigger t C)) :
    let ρ := three (frameCode w) a b
    (atWidth width v kind k).eval ρ =
      evidenceCode (denial N s x (Trigger.frame w (v.eval ρ) C t (.trigger t C) (k.eval ρ) []) []) := by
  simp only [atWidth, app₂, app₃, project, first₃, Plans.mk, eval_pairCode, hw, hk,
    eval_saveFrame w _ C t, eval_saveDenial N s x]

theorem width_draw {N x k : Nat} {s u : State} (h : draw N s x k = some u) :
    u.now.dots.length = s.now.dots.length + (k+k) := by
  have eq := width_step (N := N) (s := s) (u := u) (m := .draw x k) h 0
  simpa only [growth, nextSlot, id_eq, Nat.add_zero] using eq

def collection : Program 3 :=
  let size := leftCode.apply₁ (.proj 1 : Program 3)
  let time := rightCode.apply₁ (.proj 1 : Program 3)
  atWidth (inc size 8) (inc size 5) (fixed 5 (.proj 2)) (inc time 5)

theorem eval_collection {N x : Nat} {s u : State} (h : draw N s x 4 = some u)
    (y : Nat) (w : Frame) (a : Nat) (C : ZF.Formula) :
    collection.eval (three (frameCode w) (pair s.now.dots.length s.archive.length)
      (pair a C.code)) =
    evidenceCode (denial N u y (Trigger.frame w (s.now.dots.length+5) C (.collectAt a)
      (.trigger (.collectAt a) C) (s.archive.length+5) []) []) := by
  unfold collection
  rw [eval_atWidth _ _ _ _ N u y w C (.collectAt a)]
  all_goals simp only [inc, lit, fixed, app₁, app₂, project, second₃, last₃, eval_add,
    eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_nodeCode, kindCode, width_draw h]
  all_goals rfl

def side (offset tag : Nat) : Program 3 :=
  let size := leftCode.apply₁ (.proj 1 : Program 3)
  let time := rightCode.apply₁ (.proj 1 : Program 3)
  atWidth (inc size offset) (inc size 1) (fixed tag (.proj 2)) (inc time 1)

theorem eval_side {N : Nat} {s u : State} (x : Nat) (w : Frame) (C : ZF.Formula)
    (t : Trigger) (offset tag : Nat) (hw : u.now.dots.length = s.now.dots.length + offset)
    (hk : kindCode (.trigger t C) = node tag C.code) :
    (side offset tag).eval (three (frameCode w) (pair s.now.dots.length s.archive.length) C.code) =
    evidenceCode (denial N u x (Trigger.frame w (s.now.dots.length+1) C t
      (.trigger t C) (s.archive.length+1) []) []) := by
  unfold side
  rw [eval_atWidth _ _ _ _ N u x w C t]
  all_goals simp only [inc, lit, fixed, app₁, app₂, project, second₃, last₃,
    eval_add, eval_leftCode, eval_rightCode, unpair_pair, eval_constNat, eval_nodeCode, hw, hk]

def insertion := Plans.mk (side 4 3) (side 8 4)

theorem eval_insertion {N x y : Nat} {s u v : State} (h : draw N s x 2 = some u)
    (g : draw N u y 2 = some v) (a : Nat) (w : Frame) (C : ZF.Formula) :
    insertion.eval (three (frameCode w) (pair s.now.dots.length s.archive.length) C.code) =
    let p := s.now.dots.length+1
    let k := s.archive.length+1
    let l := denial N u y (Trigger.frame w p C .left (.trigger .left C) k []) []
    let r := denial N v a (Trigger.frame w p C .right (.trigger .right C) k []) []
    pair (evidenceCode (l.send id)) (evidenceCode r) := by
  have width : v.now.dots.length = s.now.dots.length + 8 := by
    rw [width_draw g, width_draw h]
  simp only [insertion, Plans.mk, app₂, eval_pairCode, send_same,
    eval_side (N := N) y w C .left 4 3 (width_draw h) rfl,
    eval_side (N := N) a w C .right 8 4 width rfl]

/-- The archive clock and the current width are different fields. -/
def dimensions : Program 1 :=
  pairCode.apply₂ boardWidth (Lists.size.apply₁ leftCode)

theorem eval_dimensions (s : State) :
    dimensions.eval (Fin.cases s.code Fin.elim0) = pair s.now.dots.length s.archive.length := by
  have key : (unpair s.code).1 = listCode Board.code s.archive := by
    rw [State.code, unpair_pair]
  simp only [dimensions, app₁, app₂, eval_pairCode, eval_boardWidth, eval_leftCode, key,
    Lists.eval_size]

/-- No trip occurs during preparation. Hence a single base lookup suffices
for every subsequent preparatory draw, even for different draw counts. -/
theorem same_base {N x k : Nat} {s u : State} {h : List Move}
    (ok : run N (seed N) h = some s) (drawn : draw N s x k = some u) :
    retained N (seed N) (h ++ [.draw x k]) 0 = retained N (seed N) h 0 := by
  have before := width_history ok 0
  have after := width_history (drawPlay ok drawn) 0
  rw [width_draw drawn, List.map_append, List.sum_append] at after
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, growth] at after
  omega

/-- The tape runs newest first. The third input contains a single saved
denial in collection and a pair of them in insertion. -/
def collectionBatch : Program 3 :=
  let x : Program 3 := .proj 0
  let moves := cons (drawP x (lit 2)) (cons (drawP x (lit 4)) (lit 0))
  Plans.mk moves (fixed 3 (Plans.mk (inc (.proj 1) 5) (.proj 2)))

theorem eval_collectionBatch (x n : Nat) (d : Evidence) :
    collectionBatch.eval (three x n (evidenceCode d)) =
      pair (tape [.draw x 4, .draw x 2]) (evidenceCode (.witness (n+5) d)) := by
  simp only [collectionBatch, cons, drawP, lit, Plans.mk, fixed, inc, app₂, project, first₃,
    second₃, last₃, eval_add, eval_constNat, eval_nodeCode, eval_pairCode, evidenceCode]
  rfl

def insertionBatch : Program 3 :=
  let x := leftCode.apply₁ (.proj 0 : Program 3)
  let y := rightCode.apply₁ (.proj 0 : Program 3)
  let pad := drawP y (lit 2)
  let moves := cons pad (cons pad (cons (drawP x (lit 2)) (lit 0)))
  let prepend := fun p => fixed 2 (Plans.mk (fixed 0 (lit 0)) p)
  let proof := prepend (prepend (fixed 2 (.proj 2)))
  Plans.mk moves (fixed 3 (Plans.mk (inc (.proj 1) 1) proof))

theorem eval_insertionBatch (x y n : Nat) (l r : Evidence) :
    insertionBatch.eval (three (pair x y) n (pair (evidenceCode l) (evidenceCode r))) =
      pair (tape [.draw x 2, .draw y 2, .draw y 2])
        (evidenceCode (.witness (n+1) (.pair .atom (.pair .atom (.pair l r))))) := by
  simp only [insertionBatch, cons, drawP, lit, Plans.mk, fixed, inc, app₁, app₂, project, first₃,
    second₃, last₃, eval_leftCode, eval_rightCode, unpair_pair, eval_add, eval_constNat,
    eval_nodeCode, eval_pairCode, evidenceCode]
  rfl

end TimeTravelZF.Aux.Replay.Numeric.TriggerRecord
