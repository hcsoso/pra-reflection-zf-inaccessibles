import TimeTravelZF.CertificateFuelGrade

import TimeTravelZF.CertificateRouteArrival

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

def costOf (a : Term n) := Term.binary Fuel.level a .zero

def costMove (h : Proof Δ (.eq x y)) : Proof Δ (.eq (costOf x) (costOf y)) :=
  mapTwo Fuel.level h (.refl .zero)

def costAtom (a : Term n) : Proof Δ (.eq (costOf (cons .zero a)) .zero) :=
  (unfoldAt Fuel.levelStep _ .zero).eqTrans (branchHit _ 0 (constantAt 0 _))

def costNeg (a : Term n) :
    Proof Δ (.eq (costOf (cons .one a)) (.unary .succ (costOf a))) :=
  (unfoldAt Fuel.levelStep _ .zero).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _
    (branchHit _ 1 (unaryComp .succ _ _ (fromTail _ _ _ _))))

def costPair (a b : Term n) :
    Proof Δ (.eq (costOf (split (.numeral 2) a b)) (larger (costOf a) (costOf b))) :=
  (unfoldAt Fuel.levelStep _ .zero).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2
      (TreeScan.Travel.Funding.maximumEq (fromLeft _ _ _ _ _) (fromRight _ _ _ _ _)))))

def costBind (a : Term n) :
    Proof Δ (.eq (costOf (cons (.numeral 3) a)) (costOf a)) :=
  (unfoldAt Fuel.levelStep _ .zero).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ (fromTail _ _ _ _))))

def cursorCost (h : Proof Δ (.eq s (frame x d w))) :
    Proof Δ (.eq (costOf (head s)) (costOf x)) :=
  costMove ((mapOne tailP h).eqTrans (readCursor _ _ _))

def forkCost (h : Proof Δ (.eq s (chooseChild l r d w j))) :
    Proof Δ (lower (larger (costOf l) (costOf r)) (costOf (head s))) := by
  let mid := finish (descend d) l
  refine casesOf (Internal.compare j mid) ?_ ?_
  · have right : Proof (lower j mid :: Δ) (lower j mid) := .logical (.premise .zero)
    exact replaceBound (.refl _) (cursorCost ((PRA.under _ h).eqTrans
      (lowFork right _ _))).symmEq (maxBounds _ _).conjRight
  · have left : Proof (upper j mid :: Δ) (upper j mid) := .logical (.premise .zero)
    exact replaceBound (.refl _) (cursorCost ((PRA.under _ h).eqTrans
      (highFork (strictly left) _ _))).symmEq (maxBounds _ _).conjLeft

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
