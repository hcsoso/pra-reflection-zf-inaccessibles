import TimeTravelZF.BoardCodes
import TimeTravelZF.ParamCourse

/-! Numerical lists in game states have their first entry at the head.
A shared right fold visits the tail at a smaller index. Lookup must distinguish
a missing cell from a present cell with value zero. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program.Lists
open Coding Stopping

private def step (base : Program 1) (combine : Program 3) : Program 3 :=
  let i : Program 3 := .proj 0
  let p : Program 3 := .proj 2
  let h := leftCode.apply₁ (pred.apply₁ i)
  let t := rightCode.apply₁ (pred.apply₁ i)
  let prev := readTable.apply₃ i (.proj 1) t
  ifZero.apply₃ i (base.apply₁ p) (combine.apply₃ h prev p)

/-- Input order is list, parameter. The combining operation receives the head,
the result for the tail and the unchanged parameter. -/
def fold (base : Program 1) (combine : Program 3) := paramCourse (step base combine)

theorem fold_nil (base : Program 1) (combine : Program 3) (p : Nat) :
    (fold base combine).eval (two 0 p) = base.eval (Fin.cases p Fin.elim0) := rfl

theorem fold_cons (base : Program 1) (combine : Program 3) (x t p : Nat) :
    (fold base combine).eval (two (node x t) p) =
      combine.eval (three x ((fold base combine).eval (two t p)) p) := by
  unfold fold
  rw [eval_paramCourse]
  conv => lhs; arg 1; unfold step
  simp only [app₃, app₁, project, first₃, second₃, last₃, eval_ifZero,
    show node x t ≠ 0 from node_ne_nil x t, ↓reduceIte, eval_pred,
    show node x t - 1 = pair x t from rfl, eval_leftCode, eval_rightCode, unpair_pair,
    eval_readTable_param (step base combine) p (right_lt_node x t)]

variable {α β : Type}

def append : Program 2 := fold (.proj 0) (nodeCode.apply₂ (.proj 0) (.proj 1))

theorem eval_append (f : α → Nat) (xs ys : List α) :
    append.eval (two (listCode f xs) (listCode f ys)) = listCode f (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold append at *
    rw [listCode_cons, fold_cons, ih, app₂, project, project, first₃, second₃,
      eval_nodeCode, List.cons_append, listCode_cons]

def transform (u : Program 2) : Program 2 :=
  fold (.zero 1) (nodeCode.apply₂ (u.apply₂ (.proj 0) (.proj 2)) (.proj 1))

theorem eval_transform (u : Program 2) (f : α → Nat) (g : β → Nat)
    (F : α → β) (p : Nat) (h : ∀ x, u.eval (two (f x) p) = g (F x)) (xs : List α) :
    (transform u).eval (two (listCode f xs) p) = listCode g (xs.map F) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold transform at *
    rw [listCode_cons, fold_cons, ih]
    simp only [app₂, project, first₃, second₃, last₃, h, eval_nodeCode,
      List.map_cons, listCode_cons]

def size : Program 1 :=
  (fold (.zero 1) (succ.apply₁ (.proj 1))).apply₂ (.proj 0) (.zero 1)

theorem eval_size (f : α → Nat) (xs : List α) :
    size.eval (Fin.cases (listCode f xs) Fin.elim0) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (fold (.zero 1) (succ.apply₁ (.proj 1))).eval (two (node (f x) (listCode f xs)) 0) = _
    rw [fold_cons]
    exact congrArg Nat.succ ih

/-- The first argument of drop is the number of cells to discard. -/
def drop : Program 2 :=
  .recNat (.proj 0) (ifZero.apply₃ (.proj 1) (.zero 3)
    (rightCode.apply₁ (pred.apply₁ (.proj 1))))

private theorem drop_step (n t : Nat) :
    drop.eval (two (n+1) t) =
      if drop.eval (two n t) = 0 then 0 else (unpair (drop.eval (two n t) - 1)).2 := by
  let v := drop.eval (two n t)
  change ifZero.eval (three v 0 (rightCode.eval (Fin.cases
    (pred.eval (Fin.cases v Fin.elim0)) Fin.elim0))) = _
  rw [eval_ifZero, eval_rightCode, eval_pred]

theorem eval_drop (f : α → Nat) (n : Nat) (xs : List α) :
    drop.eval (two n (listCode f xs)) = listCode f (xs.drop n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drop_step, ih, show xs.drop (n+1) = (xs.drop n).drop 1 by rw [List.drop_drop]]
    cases xs.drop n with
    | nil => rfl
    | cons x ys => simp [node]

/-- Input order is list, index. A present entry has a one-unit offset. -/
def lookup : Program 2 :=
  let xs := drop.apply₂ (.proj 1) (.proj 0)
  ifZero.apply₃ xs (constNat 2 0) (add.apply₂
    (leftCode.apply₁ (pred.apply₁ xs)) (constNat 2 1))

theorem eval_lookup (f : α → Nat) (xs : List α) (i : Nat) :
    lookup.eval (two (listCode f xs) i) = optionNatCode (xs[i]?.map f) := by
  simp only [lookup, app₃, app₂, app₁, project, first₂, last₂, eval_drop, eval_constNat,
    eval_ifZero, eval_add, eval_pred, eval_leftCode]
  rw [← List.head?_drop]
  cases xs.drop i with
  | nil => rfl
  | cons x ys => simp [node, optionNatCode]

end TimeTravelZF.Arithmetic.Program.Lists
