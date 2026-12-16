import TimeTravelZF.ProgramEval
import TimeTravelZF.EvaluationProof

/-! Factor the stage recurrence through arbitrary program symbols.
Its equations do not require evaluation of the game implementation. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Iteration
open Stopping PRLogic PRA

def stepper (update : Program 3) : Program 4 :=
  update.apply₃ (.proj 2) (.proj 3) (.proj 1)

def stages (base : Program 2) (update : Program 3) : Program 3 :=
  .recNat base (stepper update)

theorem eval_zero (base : Program 2) (update : Program 3) (N p : Nat) :
    (stages base update).eval (three 0 N p) = base.eval (two N p) := rfl

theorem eval_succ (base : Program 2) (update : Program 3) (N p i : Nat) :
    (stages base update).eval (three (i+1) N p) =
      update.eval (three N p ((stages base update).eval (three i N p))) := rfl

variable {n : Nat} {Δ : List (Formula n)} (base : Program 2) (update : Program 3)
    (i N p : Term n)

def stageTerm := Term.ternary (stages base update) i N p

def initialEquation : Proof Δ (.eq (stageTerm base update .zero N p) (.binary base N p)) :=
  by
    let args : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
    exact .equation (.recZero base (stepper update) args)

def successorEquation :
    Proof Δ (.eq (stageTerm base update (.unary .succ i) N p)
      (.ternary update N p (stageTerm base update i N p))) := by
  let args : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  let zs : Fin 4 → Term n := Fin.cases i (Fin.cases (stageTerm base update i N p) args)
  have recEq : Proof Δ (.eq (stageTerm base update (.unary .succ i) N p) (.app (stepper update) zs)) :=
    .equation (.recSucc base (stepper update) args i)
  refine recEq.eqTrans ?_
  let gs : Arguments 4 3 := .cons (.proj 2) (.cons (.proj 3) (.cons (.proj 1) .nil))
  refine Proof.replaceArgs (f := update) (xs := argumentTerms zs gs)
    (ys := Fin.cases N (Fin.cases p (Fin.cases (stageTerm base update i N p) Fin.elim0)))
    (.equation (.comp _ gs zs)) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) j
  · exact .equation (.proj 2 zs)
  · exact .equation (.proj 3 zs)
  · exact .equation (.proj 1 zs)

end TimeTravelZF.Arithmetic.Iteration
