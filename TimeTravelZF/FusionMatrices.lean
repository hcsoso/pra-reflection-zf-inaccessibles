import TimeTravelZF.FusionExtensional

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Fusion
open Script.Scan ZF.Bisimulation Rename
open Commute (remS remT envS envT delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)

open Source.Schema (selectP relationP)
open Program.Schema (sepIndex repIndex matrix)
open Transfer (atMap)

variable {a d : Term n} {xs : Fin 2 → Term n}

def readMatrix (s : Program 2) (a : Term n) :
    Proof Δ (.eq (.unary (matrix s) a) (atMap s a)) := by
  let ys : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact binaryComp (formulaRename s) (.proj 0) _ ys (.equation (.proj 0 ys)) (numeralEquation ys 0)

def separationMatrix (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (rendered (.unary (matrix sepIndex) a)) (.app (Source.Family.arg 0 3).p xs)) :=
  (mapOne (Source.render templates) ((readMatrix sepIndex a).eqTrans (separation sc))).eqTrans
    (Transfer.arg 0 3 sc e).symmEq

def replacementMatrix (i j r : Nat) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (rendered (.unary (matrix (repIndex i j r)) a))
      (.app (Source.Family.pairP i j (r+2)).p xs)) :=
  (mapOne (Source.render templates) ((readMatrix _ a).eqTrans (replacement i j r sc))).eqTrans
    (Transfer.pair i j (r+2) sc e).symmEq

end TreeScan.Fusion

end TimeTravelZF.Aux.Replay.Numeric.Internal
