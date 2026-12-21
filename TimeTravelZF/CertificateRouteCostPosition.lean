import TimeTravelZF.CertificateReplyAllowance

import TimeTravelZF.CertificateRouteCostTravel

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

open TreeScan (fitOfGap)
open TreeScan.Travel (cellSlot)

def costAtCell (h : Proof Δ (.eq (drop j (catalogue x)) (cons (cons .zero a) b)))
    (ok : Proof Δ (inForm w x)) : Proof Δ (lower (costOf x) (costOf a)) := by
  have tail := (mapOne headP h).eqTrans (pairFields.headNode _ _)
  have f : Proof Δ (focus (catalogue x) j (cons .zero a)) :=
    .conjIntro ((mapTwo .nodeCode (.refl _) tail).eqTrans h.symmEq) (pairFields.tailNode _ _)
  have span : Proof Δ (covers j .zero x) :=
    .conjIntro (fitOfGap (zeroAdd _)) (replaceBound (zeroAdd _).symmEq (.refl _)
      (TreeScan.Travel.Grid.inside (cellSlot h)))
  exact replaceBound (.refl _) (costMove (pairFields.headNode _ _)) (costAtFocus f ok span)

def costAtPosition (pos : Proof Δ (position (catalogue x) d a))
    (source : Proof Δ (inForm w x)) (body : Proof Δ (inForm i a)) :
    Proof Δ (lower (costOf x) (costOf a)) :=
  costAtCell (next (expand pos (localPair body))) source

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
