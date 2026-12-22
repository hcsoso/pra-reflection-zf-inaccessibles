import TimeTravelZF.CertificateScannerBook
import TimeTravelZF.CertificateParameterSymbol
import TimeTravelZF.CertificateSessionMinimumFold

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedSymbols
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open PathCode
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {x y z f w e : Term n}
set_option maxRecDepth 14000
set_option maxHeartbeats 650000


def callOne (h : Proof Δ (symbolOk .one f)) (a : Proof Δ (symbolOk w x)) :
    Proof Δ (symbolOk w (PathCode.unary f x)) :=
  Parameter.composition h (Fuel.consVector a (Fuel.nilVector w))

def callTwo (h : Proof Δ (symbolOk (.numeral 2) f)) (a : Proof Δ (symbolOk w x))
    (b : Proof Δ (symbolOk w y)) : Proof Δ (symbolOk w (PathCode.binary f x y)) :=
  Parameter.composition h (Fuel.consVector a (Fuel.consVector b (Fuel.nilVector w)))

def callThree (h : Proof Δ (symbolOk (.numeral 3) f)) (a : Proof Δ (symbolOk w x))
    (b : Proof Δ (symbolOk w y)) (c : Proof Δ (symbolOk w z)) :
    Proof Δ (symbolOk w (GateCode.threeArgs f x y z)) :=
  Parameter.composition h (Fuel.consVector a
    (Fuel.consVector b (Fuel.consVector c (Fuel.nilVector w))))

def branch (a : Proof Δ (symbolOk w x)) (b : Proof Δ (symbolOk w y))
    (c : Proof Δ (symbolOk w z)) : Proof Δ (symbolOk w (PathCode.branch x y z)) :=
  callThree (fixedSymbol .ifZero) a b c

def guard (a : Proof Δ (symbolOk (.numeral m) x)) (b : Proof Δ (symbolOk (.numeral m) y))
    (c : Proof Δ (symbolOk (.numeral m) z)) : Proof Δ (symbolOk (.numeral m) (PathCode.guard m x y z)) :=
  branch (callTwo (fixedSymbol .sub) a b)
    (branch (callTwo (fixedSymbol .sub) b a) c (fixedSymbol (.zero m))) (fixedSymbol (.zero m))

def either (a : Proof Δ (symbolOk (.numeral m) x)) (b : Proof Δ (symbolOk (.numeral m) y)) :
    Proof Δ (symbolOk (.numeral m) (PathCode.either m x y)) :=
  branch (guard a (fixedSymbol (constNat m 1)) (fixedSymbol (constNat m 1))) b
    (fixedSymbol (constNat m 1))

def start (a : Proof Δ (symbolOk (.numeral 2) x)) :
    Proof Δ (symbolOk (.numeral 3) (PathCode.start x)) :=
  callOne (fixedSymbol lowerCode)
    (callTwo a (fixedSymbol (.zero 3)) (fixedSymbol (.zero 3)))

def move (h : Proof Δ (.eq x y)) (v : Proof Δ (symbolOk w y)) : Proof Δ (symbolOk w x) :=
  (mapTwo Symbol.valid h (.refl _)).eqTrans v

def side (x : Term n) :
    Proof Δ (symbolOk .one (Traversal.choose x (.numeral (program leftCode))
      (.numeral (program rightCode)))) := by
  refine casesOf (zeroCases x) ?_ ?_
  · exact move ((Internal.mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _)) (fixedSymbol .leftCode)
  · exact move ((Internal.mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _)) (fixedSymbol .rightCode)

def turn (x : Term n) (h : Proof Δ (symbolOk (.numeral 3) y)) :
    Proof Δ (symbolOk (.numeral 3) (PathCode.turn x y)) :=
  callOne (side x) (callOne (fixedSymbol .rightCode) (callOne (fixedSymbol .pred) h))

end TimeTravelZF.Arithmetic.Certificate.SeedSymbols
