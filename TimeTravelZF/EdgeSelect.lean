import TimeTravelZF.CompanionProgram

/-! A finite relation is stored as an ordered edge list. Enumeration must
preserve the row order of Dots.Graph.select, even when the input list of
glue edges has duplicates. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open Coding Stopping

variable {m : Nat}

/-- Test for the distinguished truth value, even on non-Boolean inputs. -/
def ifOne (q x y : Program m) :=
  ifLt q (constNat m 1) y (ifLt q (constNat m 2) x y)

theorem eval_ifOne (q x y : Program m) (ρ : Fin m → Nat) :
    (ifOne q x y).eval ρ = if q.eval ρ = 1 then x.eval ρ else y.eval ρ := by
  simp only [ifOne, eval_ifLt, eval_constNat]
  split <;> split <;> first | omega | split <;> omega

def andP (x y : Program m) := ifOne x y (constNat m 0)
def orP (x y : Program m) := ifOne x (constNat m 1) y
def equalP (x y : Program m) :=
  ifLt x y (constNat m 0) (ifLt y x (constNat m 0) (constNat m 1))

theorem eval_andP (x y : Program m) (ρ : Fin m → Nat) :
    (andP x y).eval ρ = 1 ↔ x.eval ρ = 1 ∧ y.eval ρ = 1 := by
  rw [andP, eval_ifOne, eval_constNat]
  split <;> simp_all

theorem eval_orP (x y : Program m) (ρ : Fin m → Nat) :
    (orP x y).eval ρ = 1 ↔ x.eval ρ = 1 ∨ y.eval ρ = 1 := by
  rw [orP, eval_ifOne, eval_constNat]
  split <;> simp_all

theorem eval_equalP (x y : Program m) (ρ : Fin m → Nat) :
    (equalP x y).eval ρ = 1 ↔ x.eval ρ = y.eval ρ := by
  simp only [equalP, eval_ifLt, eval_constNat]
  split <;> first | omega | split <;> omega

namespace Lists

private def addLast : Program 2 :=
  append.apply₂ (.proj 1) (nodeCode.apply₂ (.proj 0) (constNat 2 0))

def indices : Program 1 := .recNat (.zero 0) addLast

private theorem next_indices (s : Program 2) (n : Nat) :
    (recNat (.zero 0) s).eval (Fin.cases (n+1) Fin.elim0) =
      s.eval (two n ((recNat (.zero 0) s).eval (Fin.cases n Fin.elim0))) := by
  simp only [Program.eval, Fin.cases_zero, Fin.cases_succ] <;> rfl

theorem eval_indices (n : Nat) :
    indices.eval (Fin.cases n Fin.elim0) = listCode id (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show indices.eval (Fin.cases (n+1) Fin.elim0) =
      addLast.eval (two n (indices.eval (Fin.cases n Fin.elim0))) from next_indices addLast n,
      ih, List.range_succ]
    simp only [addLast, app₂, project, last₂, first₂, eval_constNat, eval_nodeCode]
    exact eval_append id (List.range n) [n]

variable {α : Type}

def selectBy (u : Program 2) : Program 2 :=
  fold (.zero 1) (ifOne (u.apply₂ (.proj 0) (.proj 2))
    (nodeCode.apply₂ (.proj 0) (.proj 1)) (.proj 1))

theorem eval_selectBy (u : Program 2) (f : α → Nat) (p : Nat) (g : α → Bool)
    (h : ∀ x, u.eval (two (f x) p) = 1 ↔ g x = true) (xs : List α) :
    (selectBy u).eval (two (listCode f xs) p) = listCode f (xs.filter g) := by
  unfold selectBy
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [listCode_cons, fold_cons, ih]
    simp only [eval_ifOne, app₂, project, first₃, last₃, second₃, h, eval_nodeCode]
    cases hx : g x <;> simp [hx]

def existsIn (u : Program 2) : Program 2 :=
  fold (.zero 1) (orP (u.apply₂ (.proj 0) (.proj 2)) (.proj 1))

theorem eval_existsIn (u : Program 2) (f : α → Nat) (p : Nat) (g : α → Bool)
    (h : ∀ x, u.eval (two (f x) p) = 1 ↔ g x = true) (xs : List α) :
    (existsIn u).eval (two (listCode f xs) p) = 1 ↔ xs.any g = true := by
  unfold existsIn
  induction xs with
  | nil => change (0 : Nat) = 1 ↔ false = true; simp
  | cons x xs ih =>
    rw [listCode_cons, fold_cons]
    simp only [eval_orP, app₂, project, first₃, last₃, second₃, h, ih, List.any_cons,
      Bool.or_eq_true]

end Lists

namespace Diagram
open Dots Lists

abbrev edges := listCode edgeCode

theorem member_iff (es : Edges) (i j : Nat) :
    Lists.member.eval (two (edges es) (pair i j)) = 1 ↔ es.contains (i,j) = true := by
  rw [edges, eval_member, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨x,y⟩, h, eq⟩
    have e : (x,y) = (i,j) := by simpa [edgeCode] using congrArg unpair eq
    exact e ▸ h
  · exact fun h ↦ ⟨_, h, rfl⟩

private def row := transform (pairCode.apply₂ (.proj 1) (.proj 0))

private theorem eval_row (js : List Nat) (i : Nat) :
    row.eval (two (listCode id js) i) = edges (js.map (i, ·)) :=
  eval_transform (pairCode.apply₂ (.proj 1) (.proj 0)) id edgeCode (i, ·) i
    (fun j ↦ eval_pairCode i j) js

private def rows : Program 2 :=
  fold (.zero 1) (Lists.append.apply₂ (row.apply₂ (.proj 2) (.proj 0)) (.proj 1))

private theorem eval_rows (is js : List Nat) :
    rows.eval (two (listCode id is) (listCode id js)) =
      edges (is.flatMap fun i ↦ js.map (i, ·)) := by
  unfold rows
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [listCode_cons, fold_cons, ih]
    simp only [app₂, project, first₃, second₃, last₃, eval_row, List.flatMap_cons]
    exact eval_append edgeCode _ _

private theorem filtered_rows (is js : List Nat) (g : Nat → Nat → Bool) :
    (is.flatMap fun i ↦ js.map (i, ·)).filter (fun e ↦ g e.1 e.2) =
      is.flatMap fun i ↦ (js.filter (g i)).map (i, ·) := by
  have row_eq (i : Nat) :
      (js.map (i, ·)).filter (fun e ↦ g e.1 e.2) = (js.filter (g i)).map (i, ·) := by
    induction js with
    | nil => rfl
    | cons j js ih => cases h : g i j <;> simp [h, ih]
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.filter_append, row_eq, ih, List.flatMap_cons]

/-- The test receives a paired edge and a single parameter. -/
def select (test : Program 2) : Program 2 :=
  let r := indices.apply₁ (Program.proj (n := 2) 0)
  (selectBy test).apply₂ (rows.apply₂ r r) (.proj 1)

theorem eval_select (test : Program 2) (p n : Nat) (g : Nat → Nat → Bool)
    (h : ∀ i j, test.eval (two (pair i j) p) = 1 ↔ g i j = true) :
    (select test).eval (two n p) = edges (Graph.select n g) := by
  simp only [select, app₂, app₁, project, first₂, last₂, eval_indices, eval_rows]
  rw [edges, eval_selectBy test edgeCode p (fun e ↦ g e.1 e.2) (fun e ↦ h e.1 e.2),
    filtered_rows]
  rfl

end Diagram
end TimeTravelZF.Arithmetic.Program
