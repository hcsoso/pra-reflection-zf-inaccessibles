import TimeTravelZF.ParamCourse
import TimeTravelZF.SetCodes

set_option autoImplicit false

/-! A context cell stores its first formula code and its tail. The tail code is
smaller than the cell code, so both membership and mapping use course-of-values
recursion to retrieve the result already computed on the tail. -/

namespace TimeTravelZF.ZF

/-- Code a context as a list of formula codes in its original order. -/
def contextCode : Context → Nat
  | [] => 0
  | A :: Γ => Coding.node A.code (contextCode Γ)

@[simp] theorem contextCode_nil : contextCode [] = 0 := rfl

@[simp] theorem contextCode_cons (A : Formula) (Γ : Context) :
    contextCode (A :: Γ) = Coding.node A.code (contextCode Γ) := rfl

end TimeTravelZF.ZF

namespace TimeTravelZF.Arithmetic.Program

open Coding (node)
open Stopping (two three)
open ZF (Context Formula contextCode)

private def headCode {n : Nat} (c : Program n) : Program n :=
  (leftCode.apply₁ pred).apply₁ c

private def tailCode {n : Nat} (c : Program n) : Program n :=
  (rightCode.apply₁ pred).apply₁ c

private def contextMemberStep : Program 3 :=
  let c : Program 3 := .proj 0
  let wanted : Program 3 := .proj 2
  let first := headCode c
  let later := readTable.apply₃ c (.proj 1) (tailCode c)
  let hit := ifLt first wanted later (ifLt wanted first later (succ.apply₁ (.zero 3)))
  ifZero.apply₃ c (.zero 3) hit

/-- On a context code and a formula code, test membership by exact code equality. -/
def contextMember : Program 2 := paramCourse contextMemberStep

private theorem eval_contextMemberStep_node (a t table wanted : Nat) :
    contextMemberStep.eval (three (node a t) table wanted) =
      if a = wanted then 1 else readTable.eval (three (node a t) table t) := by
  let ρ := three (node a t) table wanted
  let first : Program 3 := headCode (.proj 0)
  let later : Program 3 := readTable.apply₃ (.proj 0) (.proj 1) (tailCode (.proj 0))
  have head : first.eval ρ = a := (eval_fields_node a t).1
  have rest : later.eval ρ = readTable.eval (three (node a t) table t) := by
    change readTable.eval (three (node a t) table
      ((rightCode.apply₁ pred).eval (Fin.cases (node a t) Fin.elim0))) = _
    rw [(eval_fields_node a t).2]
  change ifZero.eval (three (node a t) 0
    ((ifLt first (.proj 2) later (ifLt (.proj 2) first later (succ.apply₁ (.zero 3)))).eval ρ)) = _
  rw [eval_ifZero, ite_eq_right (show node a t ≠ 0 from Coding.node_ne_nil a t)]
  simp only [eval_ifLt, head, rest]
  change (if a < wanted then readTable.eval (three (node a t) table t) else
    if wanted < a then readTable.eval (three (node a t) table t) else 1) = _
  by_cases eq : a = wanted
  · simp [eq]
  · by_cases lt : a < wanted
    · simp [lt, eq]
    · have gt : wanted < a := by omega
      simp [lt, gt, eq]

private theorem eval_contextMember_cons (Γ : Context) (A B : Formula) :
    contextMember.eval (two (contextCode (B :: Γ)) A.code) =
      if B.code = A.code then 1 else contextMember.eval (two (contextCode Γ) A.code) := by
  rw [contextMember, eval_paramCourse, ZF.contextCode_cons, eval_contextMemberStep_node]
  exact congrArg (fun x ↦ if B.code = A.code then 1 else x)
    (eval_readTable_param contextMemberStep A.code (Coding.right_lt_node B.code (contextCode Γ)))

theorem eval_contextMember (Γ : Context) (A : Formula) :
    contextMember.eval (two (contextCode Γ) A.code) = 1 ↔ A ∈ Γ := by
  induction Γ with
  | nil =>
    have empty : contextMember.eval (two (contextCode []) A.code) = 0 := rfl
    rw [empty]
    simp
  | cons B Γ ih =>
    rw [eval_contextMember_cons]
    by_cases same : B.code = A.code
    · have sameFormula : B = A := by
        simpa only [Formula.decode_code, Option.some.injEq] using congrArg Formula.decode same
      simp [sameFormula]
    · have different : A ≠ B := fun h ↦ same (congrArg Formula.code h.symm)
      simp [same, different, ih]

private def contextMapStep (u : Program 1) : Program 2 :=
  let c : Program 2 := .proj 0
  let first := u.apply₁ (headCode c)
  let later := readTable.apply₃ c (.proj 1) (tailCode c)
  ifZero.apply₃ c (.zero 2) (nodeCode.apply₂ first later)

/-- Map a unary numerical program over the formula codes in a context. -/
def contextMap (u : Program 1) : Program 1 :=
  course (contextMapStep u)

private theorem eval_contextMapStep_node (u : Program 1) (a t table : Nat) :
    (contextMapStep u).eval (two (node a t) table) =
      node (u.eval (Fin.cases a Fin.elim0)) (readTable.eval (three (node a t) table t)) := by
  change ifZero.eval (three (node a t) 0 (nodeCode.eval (two
    (u.eval (Fin.cases ((leftCode.apply₁ pred).eval (Fin.cases (node a t) Fin.elim0)) Fin.elim0))
    (readTable.eval (three (node a t) table
      ((rightCode.apply₁ pred).eval (Fin.cases (node a t) Fin.elim0))))))) = _
  rw [eval_ifZero, ite_eq_right (show node a t ≠ 0 from Coding.node_ne_nil a t), eval_nodeCode,
    (eval_fields_node a t).1, (eval_fields_node a t).2]

theorem eval_contextMap (u : Program 1) (U : Formula → Formula)
    (realizes : ∀ A, u.eval (Fin.cases A.code Fin.elim0) = (U A).code) (Γ : Context) :
    (contextMap u).eval (Fin.cases (contextCode Γ) Fin.elim0) = contextCode (Γ.map U) := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    rw [contextMap, eval_course, ZF.contextCode_cons, eval_contextMapStep_node, realizes,
      eval_readTable (contextMapStep u) (Coding.right_lt_node A.code (contextCode Γ))]
    rw [← contextMap, ih]
    rfl

end TimeTravelZF.Arithmetic.Program
