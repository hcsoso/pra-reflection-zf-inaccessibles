
import TimeTravelZF.CertificateRouteCostPosition

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}



open TreeScan (extendBound maxBounds larger)
open Script.Scan (scopeValue)

/-- The two spare successors in the admissibility test. -/
def reserveAt (a : Term n) := Term.unary .succ (.unary .succ (costOf a))
def unused (x a : Term n) := Term.binary .sub (costOf x) (costOf a)
def fundedAt (a i : Term n) := Term.unary Fuel.numbers (plus (reserveAt a) i)

def actualLimit (w x : Term n) :
    Proof Δ (.eq (.binary Fuel.allowance w x) (.unary Fuel.numbers (reserveAt x))) := by
  let σ := slots w x
  have arg : Proof Δ (.eq (.app (.proj 1) σ) x) := .equation (.proj 1 σ)
  exact unaryComp Fuel.numbers _ σ (unaryComp .succ _ σ (unaryComp .succ _ σ
    (binaryComp Fuel.level _ _ σ arg (.equation (.zero σ)))))

def reserveGap (h : Proof Δ (lower (costOf x) (costOf a))) :
    Proof Δ (.eq (plus (reserveAt a) (unused x a)) (reserveAt x)) :=
  (succAdd _ _).eqTrans (mapOne .succ ((succAdd _ _).eqTrans (mapOne .succ h)))

def atZero (a : Term n) :
    Proof Δ (.eq (fundedAt a .zero) (.unary Fuel.numbers (reserveAt a))) :=
  mapOne Fuel.numbers (addZero _)

def atNext (a i : Term n) :
    Proof Δ (.eq (fundedAt a (.unary .succ i)) (Fuel.unary (program .succ) (fundedAt a i))) :=
  (mapOne Fuel.numbers (addSucc _ _)).eqTrans (Fuel.next _)

def fundingAt (h : Proof Δ (Compiler.permitted w x a i)) :
    Proof Δ (.eq (.binary Fuel.allowance w x) (fundedAt a (unused x a))) := by
  have bound := costAtPosition h.conjRight.conjLeft (Bounds.initial h.conjLeft)
    h.conjRight.conjRight.conjLeft
  exact (actualLimit _ _).eqTrans (mapOne Fuel.numbers (reserveGap bound).symmEq)

end Enumeration

namespace Service
open Enumeration
def localFunding :
    Proof Compiler.Layout.localInputs
      (.eq (.binary Fuel.allowance rootWidth source) (fundedAt body (unused source body))) :=
  fundingAt localData

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
