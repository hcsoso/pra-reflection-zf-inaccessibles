import TimeTravelZF.BoundaryTISpecializeSlot
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

def term (xs : List (Term n)) (d : Nat) : Num → Term n
  | .var j => plug xs d j
  | .zero => tagTerm 1 .zero
  | .succ a => tagTerm 2 (term xs d a)
  | .add a b => joinCode 3 (term xs d a) (term xs d b)
  | .mul a b => joinCode 4 (term xs d a) (term xs d b)

def projectTerm (xs : List (Term n)) (d : Nat) (w : Term n) (a : Num) :
    Proof Δ (.eq (project d w (term xs d a))
      (encode (Partial.read (atDepth d (Env.nums (frameOf w xs))) a))) := by
  match a with
  | .var j => exact slot xs d w j
  | .zero =>
    let ys : Fin 2 → Term n := Fin.cases .zero (Fin.cases (request d (Env.nums w)) Fin.elim0)
    exact (highEq protectSlot zeroSlot _ _).eqTrans (fixedEq 0 (.equation (.zero ys)))
  | .succ a => exact Partial.succEq protectSlot zeroSlot (projectTerm xs d w a)
  | .add a b => exact binEq protectSlot zeroSlot false (projectTerm xs d w a) (projectTerm xs d w b)
  | .mul a b => exact binEq protectSlot zeroSlot true (projectTerm xs d w a) (projectTerm xs d w b)
termination_by structural a

def termMatch (xs : List (Term n)) (d : Nat) (w : Term n) (a : Num) :
    Proof Δ (.eq (project d w (term xs d a)) (termLabel d (frameOf w xs) a)) :=
  (projectTerm xs d w a).eqTrans (closeEq d _ a).symmEq


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
