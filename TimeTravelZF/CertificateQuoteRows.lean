import TimeTravelZF.CertificateQuoteRun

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


open Template (Row pairMove)
variable {g : Term n}

def unaryValue (ctx : Proof Δ (envOk w g)) {j : Nat}
    (e : Proof Δ (.eq (.binary formP x .zero) (taggedAt j (.binary formP y .zero))))
    (h : Proof Δ (nonzeroTerm (.unary formulaArity x)))
    (child : Proof Δ (nonzeroTerm (.unary formulaArity y))) :
    Row Δ w g (equals (value x) (tagValue j (value y))) := by
  have row := tagRow ctx j (formProof .zero child)
  have left := (expose h).eqTrans (runMove e)
  have right : Proof Δ (.eq (tagValue j (value y)) (tagValue j (run (.binary formP y .zero)))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (expose child) (.refl _)))))
  exact row.cast (pairMove 1 left right).symmEq

def negative (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons .one x)))) :
    Row Δ w g (equals (value (cons .one x)) (tagValue 8 (value x))) :=
  unaryValue ctx (negEq x .zero) h (liveEq (Bounds.negativeArity x) h)

def existential (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons (.numeral 3) x)))) :
    Row Δ w g (equals (value (cons (.numeral 3) x)) (tagValue 11 (value x))) :=
  unaryValue ctx (exEq x .zero) h (TreeScan.bodyLive (liveEq (Bounds.existentialArity x) h))

def pairSymbol (x y : Term n) := pairedAt (.binary formP x .zero) (.binary formP y .zero)

def pairValue (x y : Term n) := combine (program .pairCode) (value x) (value y)

def conjunction (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (nonzeroTerm (.unary formulaArity (split (.numeral 2) x y)))) :
    Row Δ w g (equals (value (split (.numeral 2) x y)) (tagValue 9 (run (pairSymbol x y)))) ×
    Row Δ w g (equals (run (pairSymbol x y)) (pairValue x y)) := by
  have both := bothAt (Bounds.andArity x y) (mask .zero h)
  have l := unmask both.conjLeft
  have r := unmask both.conjRight
  have a := formProof .zero l
  have b := formProof .zero r
  have e := (expose h).eqTrans (runMove (andEq x y .zero))
  have p : Proof Δ (.eq (pairValue x y) (combine (program .pairCode)
      (run (.binary formP x .zero)) (run (.binary formP y .zero)))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (expose l) (mapTwo .nodeCode (expose r) (.refl _)))))
  exact ⟨(tagRow ctx 9 (pairOk a b)).cast (pairMove 1 e (.refl _)).symmEq,
    (composeRow ctx .pairCode a b).cast (pairMove 1 (.refl _) p).symmEq⟩

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked