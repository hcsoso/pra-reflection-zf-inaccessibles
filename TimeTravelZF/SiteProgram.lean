import TimeTravelZF.InstructionCode
import TimeTravelZF.ReplayStart

/-! A single traversal computes the height, the maximum cut requirement
and the ordered list of positive continuations. A split joins its premise
tables. A cut also places its positive premise before both tables. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Coding Stopping

def rows (P : List Site) := listCode (siteCode address) P
def summaryCode (h : Nat) (P : List Site) := pair h (pair (budgetFor P) (rows P))

private theorem bound_append (P Q : List Site) :
    budgetFor (P ++ Q) = max (budgetFor P) (budgetFor Q) := by
  have pos (R : List Site) : 1 ≤ budgetFor R := by
    cases R with
    | nil => exact Nat.le_refl _
    | cons p R => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_max_left _ _)
  induction P with
  | nil => exact (Nat.max_eq_right (pos Q)).symm
  | cons p P ih =>
    change max (sourceGrade p.hole+1) (budgetFor (P ++ Q)) =
      max (max (sourceGrade p.hole+1) (budgetFor P)) (budgetFor Q)
    rw [ih, Nat.max_assoc]

private def combine (shape op l a b : Nat) :=
  let heightL := (unpair a).1
  let heightR := (unpair b).1
  let boundL := (unpair (unpair a).2).1
  let boundR := (unpair (unpair b).2).1
  let xs := (unpair (unpair a).2).2
  let ys := (unpair (unpair b).2).2
  let joined := Lists.append.eval (two xs ys)
  let g := gradeCode.eval (Fin.cases (unpair (op-1)).2 Fin.elim0)
  if shape < 1 then pair 0 (pair 1 0)
  else if shape < 2 then pair (heightL+1) (unpair a).2
  else pair (max heightL heightR + 1)
    (if shape < 3 then pair (max boundL boundR) joined
     else pair (max (g+1) (max boundL boundR)) (node l joined))

private def scanStep : Program 2 :=
  let i : Program 2 := .proj 0
  let fst := fun x : Program 2 => leftCode.apply₁ x
  let snd := fun x : Program 2 => rightCode.apply₁ x
  let mk := fun x y : Program 2 => pairCode.apply₂ x y
  let inc := fun x : Program 2 => add.apply₂ x (constNat 2 1)
  let tag := fst (pred.apply₁ i)
  let shape := fst tag
  let op := fst (snd tag)
  let args := snd (pred.apply₁ i)
  let l := fst args
  let a := readTable.apply₃ i (.proj 1) l
  let b := readTable.apply₃ i (.proj 1) (snd args)
  let joined := Lists.append.apply₂ (snd (snd a)) (snd (snd b))
  let bound := maximum (fst (snd a)) (fst (snd b))
  let g := gradeCode.apply₁ (snd (pred.apply₁ op))
  let binary := ifLt shape (constNat 2 3) (mk bound joined)
    (mk (maximum (inc g) bound) (nodeCode.apply₂ l joined))
  ifLt shape (constNat 2 1) (mk (constNat 2 0) (mk (constNat 2 1) (constNat 2 0)))
    (ifLt shape (constNat 2 2) (mk (inc (fst a)) (snd a))
      (mk (inc (maximum (fst a) (fst b))) binary))

def scan := course scanStep

private theorem eval_step (shape op ctx l r tab : Nat) :
    scanStep.eval (two (cell shape op ctx l r) tab) =
      combine shape op l (readTable.eval (three (cell shape op ctx l r) tab l))
        (readTable.eval (three (cell shape op ctx l r) tab r)) := by
  unfold scanStep
  simp only [cell, combine, eval_maximum, app₁, app₂, app₃, project, first₂, last₂,
    eval_pred, show node (pair shape (pair op ctx)) (pair l r) - 1 =
      pair (pair shape (pair op ctx)) (pair l r) from rfl,
    eval_leftCode, eval_rightCode, unpair_pair, eval_ifLt, eval_constNat, eval_add,
    eval_pairCode, eval_nodeCode]

private theorem scan_cell (shape op ctx l r : Nat) :
    scan.eval (Fin.cases (cell shape op ctx l r) Fin.elim0) =
      combine shape op l (scan.eval (Fin.cases l Fin.elim0)) (scan.eval (Fin.cases r Fin.elim0)) := by
  let tag := pair shape (pair op ctx)
  have hp : pair l r < cell shape op ctx l r := right_lt_node tag (pair l r)
  have hl := Nat.lt_of_le_of_lt (left_le_pair l r) hp
  have hr := Nat.lt_of_le_of_lt (right_le_pair l r) hp
  unfold scan
  rw [eval_course, eval_step, eval_readTable scanStep hl, eval_readTable scanStep hr]

private theorem leaf (op ctx : Nat) :
    scan.eval (Fin.cases (cell 0 op ctx 0 0) Fin.elim0) = summaryCode 0 [] := by
  rw [scan_cell]
  rfl

private theorem unary (op l h : Nat) (P : List Site) :
    combine 1 op l (summaryCode h P) (scan.eval (Fin.cases 0 Fin.elim0)) =
      summaryCode (h+1) P := by
  simp [combine, summaryCode, unpair_pair]

private theorem split_rows (op l h k : Nat) (P Q : List Site) :
    combine 2 op l (summaryCode h P) (summaryCode k Q) =
      summaryCode (max h k + 1) (P ++ Q) := by
  simp [combine, summaryCode, rows, unpair_pair, Lists.eval_append, bound_append]

private theorem cut_rows (A : F) (Γ : Ctx) (t : Tree) (n m h k : Nat) (P Q : List Site) :
    combine 3 (node 2 (formulaCode A)) (address t (A :: Γ))
      (summaryCode h P) (summaryCode k Q) =
      summaryCode (max h k + 1) (⟨n,m,A,Γ,t⟩ :: (P ++ Q)) := by
  have grade : (unpair (node 2 (formulaCode A) - 1)).2 = formulaCode A := by
    change (unpair (pair 2 (formulaCode A))).2 = _
    rw [unpair_pair]
  have eq : budgetFor (⟨n,m,A,Γ,t⟩ :: (P ++ Q)) =
      max (sourceGrade A + 1) (budgetFor (P ++ Q)) := rfl
  simp [combine, summaryCode, rows, grade, unpair_pair, Lists.eval_append, eq, bound_append,
    eval_gradeCode, siteCode]

theorem eval_scan (t : Tree) (Γ : Ctx) (n m : Nat) :
    scan.eval (Fin.cases (address t Γ) Fin.elim0) =
      summaryCode (height t) (sites t n m Γ) := by
  induction t generalizing Γ n m <;> simp only [address, height, sites]
  case cut A l r ih jh =>
    rw [scan_cell, ih _ n m, jh _ n m]
    exact cut_rows A Γ l n m _ _ _ _
  case split A B l r ih jh =>
    rw [scan_cell, ih _ n m, jh _ n m]
    exact split_rows _ _ _ _ _ _
  case witness A l ih =>
    rw [scan_cell, ih _ (n+1) m]
    exact unary _ _ _ _
  case witnessN A l ih =>
    rw [scan_cell, ih _ n (m+1)]
    exact unary _ _ _ _
  case keep =>
    rename_i ih
    rw [scan_cell, ih _ n m]
    exact unary _ _ _ _
  case unpack =>
    rename_i ih
    rw [scan_cell, ih _ n m]
    exact unary _ _ _ _
  case doubleNeg =>
    rename_i ih
    rw [scan_cell, ih _ n m]
    exact unary _ _ _ _
  case instanceAt =>
    rename_i ih
    rw [scan_cell, ih _ n m]
    exact unary _ _ _ _
  case instanceN =>
    rename_i ih
    rw [scan_cell, ih _ n m]
    exact unary _ _ _ _
  all_goals exact leaf _ _

def tableCode : Program 1 := rightCode.apply₁ (rightCode.apply₁ scan)

theorem eval_tableCode (t : Tree) (Γ : Ctx) (n m : Nat) :
    tableCode.eval (Fin.cases (address t Γ) Fin.elim0) = rows (sites t n m Γ) := by
  simp only [tableCode, app₁, eval_scan t Γ n m, summaryCode, eval_rightCode, unpair_pair]

def treeBudget : Program 1 :=
  maximum (add.apply₂ (constNat 1 5) (mul.apply₂ (constNat 1 4) (leftCode.apply₁ scan)))
    (leftCode.apply₁ (rightCode.apply₁ scan))

theorem eval_treeBudget (t : Tree) :
    treeBudget.eval (Fin.cases (address t []) Fin.elim0) = cutBudget t := by
  simp only [treeBudget, eval_maximum, app₁, app₂, eval_scan t [] 0 0, summaryCode,
    eval_leftCode, eval_rightCode, unpair_pair, eval_add, eval_mul, eval_constNat, cutBudget, cutTable]

def skipLeft : Program 2 :=
  add.apply₂ (add.apply₂ (.proj 0) (constNat 2 1))
    (Lists.size.apply₁ (tableCode.apply₁ (.proj 1)))

theorem eval_skipLeft (pc : Nat) (w : Frame) (A : F) (Γ : Ctx) (l : Tree) :
    skipLeft.eval (two pc (address l (A :: Γ))) = rightPC pc w A Γ l := by
  simp only [skipLeft, app₁, app₂, project, first₂, last₂, eval_constNat, eval_add,
    eval_tableCode l (A :: Γ) w.reps.length w.nums.length, rows, Lists.eval_size, rightPC]

end TimeTravelZF.Aux.Replay.Numeric
