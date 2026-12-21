import TimeTravelZF.CertificateQuoteSymbols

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


def varEq (x d : Term n) :
    Proof Δ (.eq (.binary termP (cons .zero x) d) (taggedAt 0 (.unary literal x))) := by
  let step := termStep
  let src := (cons (Term.zero (n := n)) x)
  refine (unfoldAt step src d).eqTrans (branchHit _ 0 ?_)
  exact tagEq 0 (unaryComp literal _ _ (MP.right (sourceAt step src d)))

def litEq (x d : Term n) :
    Proof Δ (.eq (.binary termP (cons .one x) d) (.numeral (program (Source.Quote.num .zero)))) := by
  let step := termStep
  let src := (cons (Term.one (n := n)) x)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact constantAt _ _

def succEq (x d : Term n) :
    Proof Δ (.eq (.binary termP (cons (.numeral 2) x) d) (taggedAt 2 (.binary termP x d))) := by
  let step := termStep
  let src := (cons (.numeral 2) x)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _ (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 2 (fromTail step (.numeral 2) x d)

def plusEq (x y d : Term n) :
    Proof Δ (.eq (.binary termP (split (.numeral 3) x y) d) (taggedAt 3 (pairedAt (.binary termP x d) (.binary termP y d)))) := by
  let step := termStep
  let src := (split (.numeral 3) x y)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ (branchHit _ 3 ?_))))
  exact tagEq 3 (pairEq (fromLeft step (.numeral 3) x y d) (fromRight step (.numeral 3) x y d))

def timesEq (x y d : Term n) :
    Proof Δ (.eq (.binary termP (split (.numeral 4) x y) d) (taggedAt 4 (pairedAt (.binary termP x d) (.binary termP y d)))) := by
  let step := termStep
  let src := (split (.numeral 4) x y)
  refine (unfoldAt step src d).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _ (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ (branchSkip (i := 3) (by decide) _ ?_))))
  exact tagEq 4 (pairEq (fromLeft step (.numeral 4) x y d) (fromRight step (.numeral 4) x y d))

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked