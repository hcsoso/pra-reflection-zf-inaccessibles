import TimeTravelZF.CertificateRouteDetect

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

def unfoldCatalogue (x : Term n) :
    Proof Δ (.eq (catalogue x) (.binary (scan AnswerCode.step) x .zero)) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have a : Proof Δ (.eq (.app (.proj 0) σ) x) := .equation (.proj 0 σ)
  exact binaryComp (scan AnswerCode.step) _ _ σ a (.equation (.zero σ))

def build (h : Proof Δ (gets AnswerCode.step AnswerCode.branch x .zero y)) :
    Proof Δ (.eq (catalogue x) (bothSigns x y)) := by
  have v := sourceAt (Δ := Δ) AnswerCode.step x .zero
  exact (unfoldCatalogue x).eqTrans ((unfoldAt _ _ _).eqTrans
    (pairAt (wrapAt 1 v) (pairAt (wrapAt 0 v) h)))

def atom (x : Term n) :
    Proof Δ (.eq (catalogue (cons .zero x)) (bothSigns (cons .zero x) .zero)) :=
  build (branchHit _ 0 (constantAt 0 _))

def skipTwo {b : Program 2} (c : Program 2)
    (h : Proof Δ (gets AnswerCode.step b (cons .one x) .zero y)) :
    Proof Δ (gets AnswerCode.step (Symbol.branch 2 c b) (cons .one x) .zero y) := by
  let σ := env AnswerCode.step (cons .one x) .zero
  have tag := MP.left (sourceAt (Δ := Δ) AnswerCode.step (cons .one x) .zero)
  have u : Proof Δ (.eq (.app (Symbol.flag (lhs X) (constNat 2 2)) σ) .zero) :=
    (gateEquation _ _ _ σ tag (constantAt 2 σ)).eqTrans
      ((mapThree .ifZero (subtract 1 2)
        ((mapThree .ifZero (subtract 2 1) (.refl _) (.refl _)).eqTrans (succBranch _ _ _))
        (.refl _)).eqTrans (zeroBranch _ _))
  exact takeZero _ b c σ u h

def negative (x : Term n) :
    Proof Δ (.eq (catalogue (cons .one x)) (bothSigns (cons .one x) (catalogue x))) :=
  build (branchSkip (i := 0) (j := 1) (by decide) _ (skipTwo _
    ((fromTail AnswerCode.step .one x .zero).eqTrans (unfoldCatalogue x).symmEq)))

def binder (x : Term n) :
    Proof Δ (.eq (catalogue (cons (.numeral 3) x))
      (bothSigns (cons (.numeral 3) x) (catalogue x))) :=
  build (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 2) (by decide) _
    ((fromTail AnswerCode.step (.numeral 3) x .zero).eqTrans (unfoldCatalogue x).symmEq)))

def children (x y : Term n) := Term.binary Lists.append (catalogue x) (catalogue y)

def binary (x y : Term n) :
    Proof Δ (.eq (catalogue (split (.numeral 2) x y))
      (bothSigns (split (.numeral 2) x y) (children x y))) := by
  let j := Term.numeral (n := n) 2
  have l := (fromLeft (Δ := Δ) AnswerCode.step j x y .zero).eqTrans (unfoldCatalogue x).symmEq
  have r := (fromRight (Δ := Δ) AnswerCode.step j x y .zero).eqTrans (unfoldCatalogue y).symmEq
  exact build (branchSkip (i := 0) (j := 2) (by decide) _
    (branchHit _ 2 (binaryComp Lists.append _ _ _ l r)))

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode