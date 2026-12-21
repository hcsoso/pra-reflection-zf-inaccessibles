import TimeTravelZF.CertificateQuoteNormalize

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

def normalizeUnary (j : Nat) (hz : Ground Δ z) (hx : Ground Δ x)
    (h : Row Δ w (G.tail 0) (equals z (tagValue j x))) :
    Row Δ w (G.tail 0) (normalized j z x) :=
  normalize G j hz hx hx h ⟨_,reflRow (G.valid 0) (hx.valid w)⟩

def negRow (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons .one x)))) :
    Row Δ w (G.tail 0) (normalized 8 (value (cons .one x)) (value x)) :=
  normalizeUnary G 8 (valueGround _) (valueGround _) (negative (G.valid 0) h)

def exRow (h : Proof Δ (nonzeroTerm (.unary formulaArity (cons (.numeral 3) x)))) :
    Row Δ w (G.tail 0) (normalized 11 (value (cons (.numeral 3) x)) (value x)) :=
  normalizeUnary G 11 (valueGround _) (valueGround _) (existential (G.valid 0) h)

def andRow (h : Proof Δ (nonzeroTerm (.unary formulaArity (split (.numeral 2) x y)))) :
    Row Δ w (G.tail 0) (normalized 9 (value (split (.numeral 2) x y)) (pairValue x y)) := by
  have both := bothAt (Bounds.andArity x y) (mask .zero h)
  have l := formProof .zero (unmask both.conjLeft)
  have r := formProof .zero (unmask both.conjRight)
  have p := conjunction (G.valid 0) h
  exact normalize G 9 (valueGround _) (runGround (pairOk l r))
    (Ground.binary .pairCode (valueGround x) (valueGround y)) p.1 p.2

def splitRow (j : Nat) (hz : Ground Δ z) (hx : Proof Δ (ok x)) (hy : Proof Δ (ok y))
    (e : Proof Δ (.eq z (run (taggedAt j (pairedAt x y))))) :
    Row Δ w (G.tail 0) (normalized j z (combine (program .pairCode) (run x) (run y))) := by
  have pair := pairOk hx hy
  have r := (tagRow (G.valid 0) j pair).cast (pairMove 1 e (.refl _)).symmEq
  exact normalize G j hz (runGround pair) (Ground.binary .pairCode (runGround hx) (runGround hy))
    r (composeRow (G.valid 0) .pairCode hx hy)

def quotedTerm (x : Term n) := run (.binary termP x .zero)
def quotedPair (x y : Term n) := combine (program .pairCode) (quotedTerm x) (quotedTerm y)

def quotedOk (h : Proof Δ (nonzeroTerm (.unary termArity x))) : Proof Δ (ok (.binary termP x .zero)) :=
  termProof .zero .zero (mask _ h)

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked