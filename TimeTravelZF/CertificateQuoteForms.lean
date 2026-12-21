import TimeTravelZF.CertificateQuoteTerms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1000000


def sameEq (x y d : Term n) :
    Proof Δ (.eq (.binary atomP (split .zero x y) d) (taggedAt 6 (pairedAt (.binary termP x d) (.binary termP y d)))) := by
  let step := atomStep
  let src := (split (Term.zero (n := n)) x y)
  refine (unfoldAt step src d).eqTrans (branchHit _ 0 ?_)
  exact tagEq 6 (pairEq
    (binaryComp termP _ _ _ (leftAt step .zero x y d) (depthAt step src d))
    (binaryComp termP _ _ _ (rightAt step .zero x y d) (depthAt step src d)))

def lessEq (x y d : Term n) :
    Proof Δ (.eq (.binary atomP (split .one x y) d) (taggedAt 7 (pairedAt (.binary termP x d) (.binary termP y d)))) := by
  let step := atomStep
  let src := (split (Term.one (n := n)) x y)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ ?_)
  exact tagEq 7 (pairEq
    (binaryComp termP _ _ _ (leftAt step .one x y d) (depthAt step src d))
    (binaryComp termP _ _ _ (rightAt step .one x y d) (depthAt step src d)))

def atomEq (x d : Term n) :
    Proof Δ (.eq (.binary formP (cons .zero x) d) (.binary atomP x d)) := by
  let step := formStep
  let src := (cons (Term.zero (n := n)) x)
  refine (unfoldAt step src d).eqTrans (branchHit _ 0 ?_)
  exact binaryComp atomP _ _ _ (MP.right (sourceAt step src d)) (depthAt step src d)

def negEq (x d : Term n) :
    Proof Δ (.eq (.binary formP (cons .one x) d) (taggedAt 8 (.binary formP x d))) := by
  let step := formStep
  let src := (cons (Term.one (n := n)) x)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact tagEq 8 (fromTail step .one x d)

def exEq (x d : Term n) :
    Proof Δ (.eq (.binary formP (cons (.numeral 3) x) d) (taggedAt 11 (.binary formP x d))) := by
  let step := formStep
  let src := (cons (.numeral 3) x)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
  exact tagEq 11 (fromTail step (.numeral 3) x d)

def andEq (x y d : Term n) :
    Proof Δ (.eq (.binary formP (split (.numeral 2) x y) d) (taggedAt 9 (pairedAt (.binary formP x d) (.binary formP y d)))) := by
  let step := formStep
  let src := (split (.numeral 2) x y)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _ (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 9 (pairEq (fromLeft step (.numeral 2) x y d) (fromRight step (.numeral 2) x y d))

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked