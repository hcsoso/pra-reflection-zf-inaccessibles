import TimeTravelZF.AuxInterpret
import TimeTravelZF.Checker
import TimeTravelZF.TupleReflection

/-! Link the same numerical check used by the stopping and reflection
formulas to the input of the auxiliary proof transformation. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open Arithmetic Arithmetic.Stopping Coding

theorem accepted (p : Nat) :
    Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1 ↔ (compileCode p).isSome = true := by
  rw [compileCode_exact, Program.eval_refuteZF]

def refutationInput (p : Nat) (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    Der 0 0 [] :=
  refuteCode p ((Program.eval_refuteZF p).mp ok)

def sentenceCode (a : Signed.Formula) (xs : List Nat) :=
  Program.conclusionAt.eval (two a.code (tupleCode xs))

theorem reflectionInput_iff (p : Nat) (a : Signed.Formula) (xs : List Nat)
    (scope : a.arity ≤ xs.length) :
    Program.checkZF.eval (two p (sentenceCode a xs)) = 1 ↔
      ZF.PrfZF p (ZF.Omega.sentence a xs).code = true := by
  rw [Program.eval_checkZF, sentenceCode, Program.eval_conclusionAt,
    ZF.tupleConclusion_eq a xs scope]

def reflectionInput (p : Nat) (a : Signed.Formula) (xs : List Nat)
    (scope : a.arity ≤ xs.length)
    (ok : Program.checkZF.eval (two p (sentenceCode a xs)) = 1) :
    Der 0 0 [(F.embed (ZF.Bisimulation.templates.translate (ZF.Omega.sentence a xs))).neg] :=
  translateCode p _ ((reflectionInput_iff p a xs scope).mp ok)

end TimeTravelZF.Aux
