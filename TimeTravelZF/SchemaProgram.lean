import TimeTravelZF.RenameProgram

/-!
# Primitive recursive codes for the ZF schemas

Each occurrence of a schema matrix has its own renaming of the distinguished variables
and parameters. The fixed index maps below act only on free slots. The formula renamer
takes care of the bound variables inside the matrix.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program

open Stopping ZF

namespace Schema

variable {m : Nat}

/-- Constructing the code of a formula from programs for its immediate constituents. -/
def negP (x : Program m) := nodeCode.apply₂ (constNat m 2) x
def conjP (x y : Program m) := nodeCode.apply₂ (constNat m 3) (pairCode.apply₂ x y)
def exP (x : Program m) := nodeCode.apply₂ (constNat m 4) x
def allP (x : Program m) := negP (exP (negP x))
def impP (x y : Program m) := negP (conjP x (negP y))
def iffP (x y : Program m) := conjP (impP x y) (impP y x)

def eqP (i j : Nat) : Program m :=
  nodeCode.apply₂ (constNat m 0) (pairCode.apply₂ (constNat m i) (constNat m j))

def memP (i j : Nat) : Program m :=
  nodeCode.apply₂ (constNat m 1) (pairCode.apply₂ (constNat m i) (constNat m j))

theorem eval_eqP (ρ : Fin m → Nat) (i j : Nat) :
    (eqP i j).eval ρ = (Formula.eq i j).code := by
  simp only [eqP, app₂, eval_constNat, eval_pairCode, eval_nodeCode, Formula.code]

theorem eval_memP (ρ : Fin m → Nat) (i j : Nat) :
    (memP i j).eval ρ = (Formula.mem i j).code := by
  simp only [memP, app₂, eval_constNat, eval_pairCode, eval_nodeCode, Formula.code]

variable {ρ : Fin m → Nat} {x y : Program m} {A B : Formula}

theorem eval_negP (hx : x.eval ρ = A.code) : (negP x).eval ρ = A.neg.code := by
  rw [negP, app₂, eval_constNat, hx, eval_nodeCode, Formula.code]

theorem eval_conjP (hx : x.eval ρ = A.code) (hy : y.eval ρ = B.code) :
    (conjP x y).eval ρ = (A.conj B).code := by
  rw [conjP, app₂, app₂, eval_constNat, hx, hy, eval_pairCode, eval_nodeCode, Formula.code]

theorem eval_exP (hx : x.eval ρ = A.code) : (exP x).eval ρ = A.ex.code := by
  rw [exP, app₂, eval_constNat, hx, eval_nodeCode, Formula.code]

theorem eval_allP (hx : x.eval ρ = A.code) : (allP x).eval ρ = A.all.code :=
  eval_negP (eval_exP (eval_negP hx))

theorem eval_impP (hx : x.eval ρ = A.code) (hy : y.eval ρ = B.code) :
    (impP x y).eval ρ = (A.imp B).code :=
  eval_negP (eval_conjP hx (eval_negP hy))

theorem eval_iffP (hx : x.eval ρ = A.code) (hy : y.eval ρ = B.code) :
    (iffP x y).eval ρ = (A.iff B).code :=
  eval_conjP (eval_impP hx hy) (eval_impP hy hx)

/-- Separation inserts two slots after its distinguished element. -/
def sepIndex : Program 2 :=
  ifZero.apply₃ (.proj 0) (.zero 2) (add.apply₂ (.proj 0) (constNat 2 2))

/-- Replacement sends its two distinguished variables to `i` and `j`. Each remaining
slot is shifted by `d`, which is one for existence and two for uniqueness and image. -/
def repIndex (i j d : Nat) : Program 2 :=
  let k : Program 2 := .proj 0
  ifZero.apply₃ k (constNat 2 i)
    (ifZero.apply₃ (pred.apply₁ k) (constNat 2 j) (add.apply₂ k (constNat 2 d)))

theorem eval_sepIndex (k : Nat) :
    sepIndex.eval (two k 0) = push 0 (fun r ↦ r + 3) k := by
  simp only [sepIndex, app₃, app₂, eval_ifZero, eval_add, eval_constNat, project, first₂]
  cases k <;> rfl

theorem eval_repIndex (i j d k : Nat) :
    (repIndex i j d).eval (two k 0) = push i (push j (fun r ↦ r + 2 + d)) k := by
  simp only [repIndex, app₃, app₂, app₁, eval_ifZero, eval_pred, eval_add, eval_constNat,
    project, first₂]
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

def matrix (s : Program 2) : Program 1 :=
  (formulaRename s).apply₂ (.proj 0) (constNat 1 0)

theorem eval_sepMatrix (A : Formula) :
    (matrix sepIndex).eval (Fin.cases A.code Fin.elim0) =
      (A.rename (push 0 (fun r ↦ r + 3))).code := by
  change (formulaRename sepIndex).eval (two A.code 0) = _
  rw [eval_formulaRename, funext eval_sepIndex]

theorem eval_repMatrix (A : Formula) (i j d : Nat) :
    (matrix (repIndex i j d)).eval (Fin.cases A.code Fin.elim0) =
      (A.rename (push i (push j (fun r ↦ r + 2 + d)))).code := by
  change (formulaRename (repIndex i j d)).eval (two A.code 0) = _
  rw [eval_formulaRename, funext (eval_repIndex i j d)]

end Schema

open Schema

def separationCode : Program 1 :=
  allP (exP (allP (iffP (memP 0 1) (conjP (memP 0 2) (matrix sepIndex)))))

theorem eval_separationCode (A : Formula) :
    separationCode.eval (Fin.cases A.code Fin.elim0) = (separationTemplate A).code := by
  let ρ : Fin 1 → Nat := Fin.cases A.code Fin.elim0
  exact eval_allP (eval_exP (eval_allP (eval_iffP (eval_memP ρ 0 1)
    (eval_conjP (eval_memP ρ 0 2) (eval_sepMatrix A)))))

def replacementCode : Program 1 :=
  let witness := matrix (repIndex 1 0 1)
  let competitor := matrix (repIndex 2 0 2)
  let output := matrix (repIndex 0 1 2)
  let premise := allP (impP (memP 0 1)
    (exP (conjP witness (allP (impP competitor (eqP 0 1))))))
  let image := exP (allP (iffP (memP 0 1) (exP (conjP (memP 0 3) output))))
  allP (impP premise image)

theorem eval_replacementCode (A : Formula) :
    replacementCode.eval (Fin.cases A.code Fin.elim0) = (replacementTemplate A).code := by
  let ρ : Fin 1 → Nat := Fin.cases A.code Fin.elim0
  have uniqueness := eval_allP (eval_impP (eval_repMatrix A 2 0 2) (eval_eqP ρ 0 1))
  have premise := eval_allP (eval_impP (eval_memP ρ 0 1)
    (eval_exP (eval_conjP (eval_repMatrix A 1 0 1) uniqueness)))
  have image := eval_exP (eval_allP (eval_iffP (eval_memP ρ 0 1)
    (eval_exP (eval_conjP (eval_memP ρ 0 3) (eval_repMatrix A 0 1 2)))))
  exact eval_allP (eval_impP premise image)

/-- The recursion counter comes first, followed by the formula code. -/
def closeCode : Program 2 := .recNat (.proj 0) (allP (.proj 1))

private theorem close_all (n : Nat) (A : Formula) :
    (Formula.close n A).all = Formula.close n A.all := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => exact ih A.all

theorem eval_closeCode (n : Nat) (A : Formula) :
    closeCode.eval (two n A.code) = (Formula.close n A).code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let ρ := three n (closeCode.eval (two n A.code)) A.code
    have prev : (proj (n := 3) 1).eval ρ = (Formula.close n A).code := ih
    have next := eval_allP prev
    rw [close_all] at next
    exact next

end TimeTravelZF.Arithmetic.Program
