import TimeTravelZF.CertificateQuoteConstructors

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


open Template (Row Ambient pairMove)
variable (G : Ambient Δ w)

def equalRow (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons .zero (split (.numeral 0) x y))))) :
    Row Δ w (G.tail 0) (normalized 6 (value (cons .zero (split (.numeral 0) x y))) (quotedPair x y)) := by
  have both := bothAt (Bounds.sameArity x y) (mask .zero (liveEq (Bounds.atomicArity (split (.numeral 0) x y)) h))
  have l := quotedOk (unmask both.conjLeft)
  have r := quotedOk (unmask both.conjRight)
  exact splitRow G 6 (valueGround _) l r
    ((expose h).eqTrans (runMove ((atomEq _ _).eqTrans (sameEq x y .zero))))

def lessRow (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons .zero (split (.numeral 1) x y))))) :
    Row Δ w (G.tail 0) (normalized 7 (value (cons .zero (split (.numeral 1) x y))) (quotedPair x y)) := by
  have both := bothAt (Bounds.lessArity x y) (mask .zero (liveEq (Bounds.atomicArity (split (.numeral 1) x y)) h))
  have l := quotedOk (unmask both.conjLeft)
  have r := quotedOk (unmask both.conjRight)
  exact splitRow G 7 (valueGround _) l r
    ((expose h).eqTrans (runMove ((atomEq _ _).eqTrans (lessEq x y .zero))))

def addRow (h : Proof Δ (nonzeroTerm (.unary termArity (split (.numeral 3) x y)))) :
    Row Δ w (G.tail 0) (normalized 3 (quotedTerm (split (.numeral 3) x y)) (quotedPair x y)) := by
  have both := bothAt (Bounds.plusEq x y) (mask .zero h)
  have l := quotedOk (unmask both.conjLeft)
  have r := quotedOk (unmask both.conjRight)
  exact splitRow G 3 (runGround (quotedOk h)) l r
    (runMove (plusEq x y .zero))

def mulRow (h : Proof Δ (nonzeroTerm (.unary termArity (split (.numeral 4) x y)))) :
    Row Δ w (G.tail 0) (normalized 4 (quotedTerm (split (.numeral 4) x y)) (quotedPair x y)) := by
  have both := bothAt (Bounds.timesEq x y) (mask .zero h)
  have l := quotedOk (unmask both.conjLeft)
  have r := quotedOk (unmask both.conjRight)
  exact splitRow G 4 (runGround (quotedOk h)) l r
    (runMove (timesEq x y .zero))

def succRow (h : Proof Δ (nonzeroTerm (.unary termArity (cons (.numeral 2) x)))) :
    Row Δ w (G.tail 0) (normalized 2 (quotedTerm (cons (.numeral 2) x)) (quotedTerm x)) := by
  have a := quotedOk (liveEq (Bounds.nextEq x) h)
  have e := runMove (succEq (Δ := Δ) x .zero)
  exact normalizeUnary G 2 (runGround (quotedOk h)) (runGround a)
    ((tagRow (G.valid 0) 2 a).cast (pairMove 1 e (.refl _)).symmEq)

def varRow (x : Term n) :
    Row Δ w (G.tail 0) (normalized 0 (quotedTerm (cons .zero x)) (run (.unary literal x))) := by
  have l := literalOk (Δ := Δ) x
  have left := (mapTwo Symbol.valid (varEq x .zero) (.refl _)).eqTrans (tagOk 0 l)
  have e := runMove (varEq (Δ := Δ) x .zero)
  exact normalizeUnary G 0 (runGround left) (runGround l)
    ((tagRow (G.valid 0) 0 l).cast (pairMove 1 e (.refl _)).symmEq)

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked