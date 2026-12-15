import TimeTravelZF.Course
import TimeTravelZF.ArityLaws
import TimeTravelZF.SetArityLaws

/-!
# A primitive recursive test for arithmetic formula codes

Use two finite tables. The first computes the arities of terms, and hence of atoms.
The second computes formula arities, consulting the first at an atomic occurrence.
A zero entry indicates a malformed expression. A positive entry is one more than
the number of input slots. Only the final test enforces the bound on free variables.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Stopping
open Signed.Arity (t a f)

namespace ArityProgram
variable {m : Nat}

private def zeroIf (q u v : Program m) := ifZero.apply₃ q u v

private theorem eval_zeroIf (q u v : Program m) (ρ : Fin m → Nat) :
    (zeroIf q u v).eval ρ = if q.eval ρ = 0 then u.eval ρ else v.eval ρ :=
  eval_ifZero _ _ _

private theorem eval_zero (ρ : Fin m → Nat) : (Program.zero m).eval ρ = 0 := rfl

private theorem eval_succ (p : Program m) (ρ : Fin m → Nat) :
    (succ.apply₁ p).eval ρ = p.eval ρ + 1 := rfl

private theorem eval_prev (p : Program m) (ρ : Fin m → Nat) :
    (pred.apply₁ p).eval ρ = p.eval ρ - 1 := eval_pred _

private def select (q : Program m) : List (Program m) → Program m
  | [] => .zero m
  | x :: xs => zeroIf q x (select (pred.apply₁ q) xs)

private theorem eval_select (q : Program m) (xs : List (Program m)) (ρ : Fin m → Nat) :
    (select q xs).eval ρ = (xs.map (fun x ↦ x.eval ρ)).getD (q.eval ρ) 0 := by
  induction xs generalizing q with
  | nil => simp [select, eval_zero, List.getD]
  | cons x xs ih =>
    simp only [select, eval_zeroIf, ih, eval_prev, List.map_cons]
    cases q.eval ρ with
    | zero => rfl
    | succ i => simp [List.getD]

private def join (x y : Program m) :=
  zeroIf x (.zero m) (zeroIf y (.zero m) (ifLt x y y x))

private theorem eval_join (x y : Program m) (ρ : Fin m → Nat) :
    (join x y).eval ρ = Signed.Arity.join (x.eval ρ) (y.eval ρ) := by
  simp only [join, eval_zeroIf, eval_zero, eval_ifLt, Signed.Arity.join]
  split <;> first | rfl | split <;> first | rfl | split <;> omega

private def bindArity (x : Program m) :=
  ifLt x (succ.apply₁ (succ.apply₁ (.zero m))) x (pred.apply₁ x)

private theorem eval_bind (x : Program m) (ρ : Fin m → Nat) :
    (bindArity x).eval ρ = Signed.Arity.bind (x.eval ρ) := by
  simp only [bindArity, eval_ifLt, eval_succ, eval_zero, eval_prev, Signed.Arity.bind]

private def input : Program 2 := .proj 0
private def tag : Program 2 := (leftCode.apply₁ pred).apply₁ input
private def field : Program 2 := (rightCode.apply₁ pred).apply₁ input
private def left : Program 2 := leftCode.apply₁ field
private def right : Program 2 := rightCode.apply₁ field
private def read (x : Program 2) := readTable.apply₃ input (.proj 1) x

private def atNode (branches : List (Program 2)) : Program 2 :=
  zeroIf input (.zero 2) (select tag branches)

private def args (g : Program 2) (i : Nat) := two i ((table g).eval (Fin.cases i Fin.elim0))

private def run (p : Program 1) (i : Nat) := p.eval (Fin.cases i Fin.elim0)

private theorem at_zero (xs : List (Program 2)) : run (course (atNode xs)) 0 = 0 := rfl

private theorem at_node (xs : List (Program 2)) (c p : Nat) :
    run (course (atNode xs)) (node c p) =
      (xs.map (fun x ↦ x.eval (args (atNode xs) (node c p)))).getD c 0 := by
  change (zeroIf input (.zero 2) (select tag xs)).eval (args (atNode xs) (node c p)) = _
  rw [eval_zeroIf, ite_eq_right (show input.eval (args (atNode xs) (node c p)) ≠ 0 from
    Nat.succ_ne_zero _), eval_select]
  rw [show tag.eval (args (atNode xs) (node c p)) = c from (eval_fields_node c p).1]

private theorem field_val (g : Program 2) (c p : Nat) :
    field.eval (args g (node c p)) = p := (eval_fields_node c p).2

private theorem left_val (g : Program 2) (c p : Nat) :
    left.eval (args g (node c p)) = (unpair p).1 := by
  exact (eval_leftCode (field.eval (args g (node c p)))).trans
    (congrArg (fun v ↦ (unpair v).1) (field_val g c p))

private theorem right_val (g : Program 2) (c p : Nat) :
    right.eval (args g (node c p)) = (unpair p).2 := by
  exact (eval_rightCode (field.eval (args g (node c p)))).trans
    (congrArg (fun v ↦ (unpair v).2) (field_val g c p))

private theorem read_val (g x : Program 2) (i : Nat) (h : x.eval (args g i) < i) :
    (read x).eval (args g i) = run (course g) (x.eval (args g i)) :=
  eval_readTable g h

private theorem smaller (g : Program 2) (c p : Nat) :
    field.eval (args g (node c p)) < node c p ∧
    left.eval (args g (node c p)) < node c p ∧
    right.eval (args g (node c p)) < node c p := by
  rw [field_val, left_val, right_val]
  have lt := right_lt_node c p
  exact ⟨lt, Nat.lt_of_le_of_lt (unpair_fst_le p) lt, Nat.lt_of_le_of_lt (unpair_snd_le p) lt⟩

private def termBranches : List (Program 2) :=
  let combine := join (read left) (read right)
  [succ.apply₁ (succ.apply₁ field), zeroIf field (succ.apply₁ (.zero 2)) (.zero 2),
    read field, combine, combine]

def termArity := course (atNode termBranches)

theorem eval_term (i : Nat) : run termArity i = t i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact (at_zero termBranches).trans Signed.Arity.t_zero.symm
    | succ i =>
      obtain ⟨c, p, eq⟩ : ∃ c p, i + 1 = node c p :=
        ⟨_, _, congrArg Nat.succ (pair_unpair i).symm⟩
      rw [eq] at ih ⊢
      let g := atNode termBranches
      have bounds := smaller g c p
      have sub (x : Program 2) (h : x.eval (args g (node c p)) < node c p) :
          (read x).eval (args g (node c p)) = t (x.eval (args g (node c p))) :=
        (read_val g x _ h).trans (ih _ h)
      rw [termArity, at_node, Signed.Arity.t_node]
      change (termBranches.map (fun x ↦ x.eval (args g (node c p)))).getD c 0 = _
      simp only [termBranches, List.map_cons, List.map_nil, eval_join, eval_zeroIf,
        eval_zero, eval_succ, sub field bounds.1, sub left bounds.2.1, sub right bounds.2.2,
        field_val, left_val, right_val]
      rcases c with _ | _ | _ | _ | _ | c <;> rfl

private def atomBranches : List (Program 2) :=
  let result := join (termArity.apply₁ left) (termArity.apply₁ right)
  [result, result]

def atomArity := course (atNode atomBranches)

private theorem apply_term (x : Program 2) (ρ : Fin 2 → Nat) :
    (termArity.apply₁ x).eval ρ = t (x.eval ρ) := eval_term _

theorem eval_atom (i : Nat) : run atomArity i = a i := by
  cases i with
  | zero => exact (at_zero atomBranches).trans Signed.Arity.a_zero.symm
  | succ i =>
    obtain ⟨c, p, eq⟩ : ∃ c p, i + 1 = node c p := ⟨_, _, congrArg Nat.succ (pair_unpair i).symm⟩
    rw [eq, atomArity, at_node, Signed.Arity.a_node]
    simp only [atomBranches, List.map_cons, List.map_nil, eval_join, apply_term,
      left_val, right_val]
    rcases c with _ | _ | c <;> rfl

private def formulaBranches : List (Program 2) :=
  [atomArity.apply₁ field, read field, join (read left) (read right), bindArity (read field)]

def formulaArity := course (atNode formulaBranches)

private theorem apply_atom (x : Program 2) (ρ : Fin 2 → Nat) :
    (atomArity.apply₁ x).eval ρ = a (x.eval ρ) := eval_atom _

theorem eval_formula (i : Nat) : run formulaArity i = f i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact (at_zero formulaBranches).trans Signed.Arity.f_zero.symm
    | succ i =>
      obtain ⟨c, p, eq⟩ : ∃ c p, i + 1 = node c p :=
        ⟨_, _, congrArg Nat.succ (pair_unpair i).symm⟩
      rw [eq] at ih ⊢
      let g := atNode formulaBranches
      have bounds := smaller g c p
      have sub (x : Program 2) (h : x.eval (args g (node c p)) < node c p) :
          (read x).eval (args g (node c p)) = f (x.eval (args g (node c p))) :=
        (read_val g x _ h).trans (ih _ h)
      rw [formulaArity, at_node, Signed.Arity.f_node]
      change (formulaBranches.map (fun x ↦ x.eval (args g (node c p)))).getD c 0 = _
      simp only [formulaBranches, List.map_cons, List.map_nil, eval_join, eval_bind,
        apply_atom, sub field bounds.1, sub left bounds.2.1, sub right bounds.2.2,
        field_val, left_val, right_val]
      rcases c with _ | _ | _ | _ | c <;> rfl

end ArityProgram

open ArityProgram

/-- The guard in equation (1) of the manuscript. -/
def validArith : Program 1 :=
  let one : Program 1 := succ.apply₁ (.zero 1)
  ifZero.apply₃ formulaArity (.zero 1)
    (ifLt formulaArity (succ.apply₁ (succ.apply₁ one)) one (.zero 1))

theorem eval_validArith (e : Nat) :
    validArith.eval (Fin.cases e Fin.elim0) = 1 ↔ Signed.FormArith e = true := by
  let ρ : Fin 1 → Nat := Fin.cases e Fin.elim0
  let one : Program 1 := succ.apply₁ (.zero 1)
  let threeP := succ.apply₁ (succ.apply₁ one)
  change ifZero.eval (three (formulaArity.eval ρ) 0
    ((ifLt formulaArity threeP one (.zero 1)).eval ρ)) = 1 ↔ Signed.FormArithAt 1 e = true
  rw [eval_ifZero, eval_ifLt, ← Signed.Arity.f_iff,
    show formulaArity.eval ρ = f e from eval_formula e]
  change (if f e = 0 then 0 else if f e < 3 then 1 else 0) = (1 : Nat) ↔ _
  split <;> first | omega | split <;> omega

namespace ArityProgram

/-- Atomic ZF formulas carry two raw indices, each starting at zero. -/
private def indexBound : Program 2 :=
  succ.apply₁ (succ.apply₁ (ifLt left right right left))

private theorem eval_indexBound (ρ : Fin 2 → Nat) :
    indexBound.eval ρ = max (left.eval ρ) (right.eval ρ) + 2 := by
  rw [indexBound, eval_succ, eval_succ, eval_ifLt]
  split <;> omega

private def setBranches : List (Program 2) :=
  [indexBound, indexBound, read field, join (read left) (read right), bindArity (read field)]

/-- Zero for malformed ZF formulas and one plus the free-variable bound otherwise. -/
def setArity : Program 1 := course (atNode setBranches)

theorem eval_setArity (i : Nat) : setArity.eval (Fin.cases i Fin.elim0) = ZF.Arity.f i := by
  change run setArity i = _
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => exact (at_zero setBranches).trans ZF.Arity.f_zero.symm
    | succ i =>
      obtain ⟨c, p, eq⟩ : ∃ c p, i + 1 = node c p :=
        ⟨_, _, congrArg Nat.succ (pair_unpair i).symm⟩
      rw [eq] at ih ⊢
      let g := atNode setBranches
      have bounds := smaller g c p
      have sub (x : Program 2) (h : x.eval (args g (node c p)) < node c p) :
          (read x).eval (args g (node c p)) = ZF.Arity.f (x.eval (args g (node c p))) :=
        (read_val g x _ h).trans (ih _ h)
      rw [setArity, at_node, ZF.Arity.f_node]
      change (setBranches.map (fun x ↦ x.eval (args g (node c p)))).getD c 0 = _
      simp only [setBranches, List.map_cons, List.map_nil, eval_indexBound, eval_join, eval_bind,
        sub field bounds.1, sub left bounds.2.1, sub right bounds.2.2,
        field_val, left_val, right_val]

end ArityProgram

/-- Test whether the second input codes a ZF formula scoped by the first input. -/
def scopedZF : Program 2 :=
  let bound := setArity.apply₁ (.proj 1)
  let limit := succ.apply₁ (succ.apply₁ (Program.proj (n := 2) 0))
  zeroIf bound (.zero 2) (ifLt bound limit (succ.apply₁ (.zero 2)) (.zero 2))

theorem eval_scopedZF_result (n e : Nat) :
    scopedZF.eval (two n e) = if 0 < ZF.Arity.f e ∧ ZF.Arity.f e ≤ n + 1 then 1 else 0 := by
  have bound : (setArity.apply₁ (.proj 1)).eval (two n e) = ZF.Arity.f e := eval_setArity e
  simp only [scopedZF, eval_zeroIf, eval_ifLt, eval_zero, eval_succ, bound]
  change (if ZF.Arity.f e = 0 then 0 else if ZF.Arity.f e < n + 2 then 1 else 0) = _
  split <;> split <;> first | omega | split <;> omega

theorem eval_scopedZF (n e : Nat) :
    scopedZF.eval (two n e) = 1 ↔ ∃ A : ZF.Formula, A.code = e ∧ A.Scoped n := by
  rw [eval_scopedZF_result, ← ZF.Arity.f_iff]
  split <;> simp_all

theorem eval_scopedZF_zero (n e : Nat) :
    scopedZF.eval (two n e) = 0 ↔ ¬ ∃ A : ZF.Formula, A.code = e ∧ A.Scoped n := by
  rw [← eval_scopedZF, eval_scopedZF_result]
  split <;> decide

end TimeTravelZF.Arithmetic.Program
