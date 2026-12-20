import TimeTravelZF.CertificateProjectedInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b : Term n}


open ArityProgram (formulaArity)
def truthP := ifZero.apply₃ formulaArity (constNat 1 (node 0 0))
  (Projected.formP.apply₂ (.proj 0) (.zero 1))

theorem truthEval (A : Signed.Formula) (j : Nat) :
    truthP.eval (Fin.cases A.code Fin.elim0) = formula (truth A j) := by
  have h : formulaArity.eval (Fin.cases A.code Fin.elim0) = A.arity + 1 :=
    (ArityProgram.eval_formula A.code).trans (Signed.Arity.f_code A)
  rw [truthP,app₃,eval_ifZero,h,SourceProgram.rootEval,Projected.atTuple A j]
  rfl

def truthOk (w x : Term n) : Proof Δ (well (.unary .succ w) (.unary truthP x)) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  let u := Term.unary formulaArity x
  refine casesOf (zeroCases u) ?_ ?_
  · have h : Proof (.eq u .zero :: Δ) (.eq u .zero) := .logical (.premise .zero)
    exact Translation.moveWell (takeZero _ _ _ xs h
      ((constantAt (node 0 0) xs).eqTrans (nodeNumeral 0 0))) (bottomOk _)
  · let E := Formula.eq u (.unary .succ (.unary .pred u))
    have h : Proof (E :: Δ) E := .logical (.premise .zero)
    exact Translation.moveWell (takeSucc _ _ _ xs h
      (binaryComp Projected.formP _ _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))))
      (TupleSyntax.formProof (Script.Scan.liveEq h.symmEq (.succNotZero _)))

end TimeTravelZF.Arithmetic.Certificate.ClaimCode