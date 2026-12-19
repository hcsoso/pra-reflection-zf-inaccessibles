import TimeTravelZF.BoundaryTILiteralPairProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open Aux.Rows (represents)
open TreeScan.Travel.Agreement

def failure := ((represents (.var 0) 1).conj (Rows.successor 0 1)).conj
  (represents (.succ (.var 0)) 0).neg

theorem first : failure.ex.inst 0 =
    (((represents (.var 0) 1).conj (Rows.successor 0 1)).conj
      (represents (.succ (.var 0)) 0).neg).ex := by
  simp only [failure,F.inst,F.rename,Rows.renameRep,renSucc]
  rfl

theorem second : afterPair failure 0 1 =
    ((represents (.var 0) 0).conj (Rows.successor 1 0)).conj
      (represents (.succ (.var 0)) 1).neg := by
  simp only [afterPair,failure,F.inst,F.rename,Rows.renameRep,renSucc]
  rfl

def stepPair : Pair 2 where
  P := failure
  x := 0
  y := 1
  A := represents (.var 0) 0
  B := Rows.successor 1 0
  C := (represents (.succ (.var 0)) 1).neg
  hx := by decide
  hy := by decide
  fx := by rw [first]; decide
  fy := by rw [second]; decide
  eq := second

def steps (q : Program 3) :=
  eitherP (rule successorBody) (eitherP Inst.rule (eitherP splitRule
    (eitherP cutRule (eitherP clashRule q))))

def stepRules (q : Program 3) : ObjectRules (steps q) :=
  ⟨.second (.second (.second (.first .here))),
    .second (.second (.second (.second (.first .here)))),.second (.first .here)⟩

def stepInPRA (q : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (stepPair.law (steps q) (.var 2) (.var 1) (.var 0))))) :=
  stepPair.inPRA (by change successorBody.obj ≤ 2; decide) (stepRules q)
    (.second (.second (.first .here))) (.first .here)

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
