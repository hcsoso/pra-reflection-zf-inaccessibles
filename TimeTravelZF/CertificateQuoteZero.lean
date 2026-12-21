import TimeTravelZF.CertificateQuoteArithmetic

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
open Coding (node)
variable (G : Ambient Δ w)

def fixedBinary (p : Program 2) (i j : Nat) :
    Proof Δ (.eq (.numeral (applied (program p) i j)) (code (program p) (.numeral i) (.numeral j))) := by
  have args := (nodeNumeral (Δ := Δ) i (node j 0)).eqTrans
    (mapTwo .nodeCode (.refl _) (nodeNumeral j 0))
  have fn := (nodeNumeral (Δ := Δ) (program p) (node i (node j 0))).eqTrans (mapTwo .nodeCode (.refl _) args)
  have ar := (nodeNumeral (Δ := Δ) 2 (node (program p) (node i (node j 0)))).eqTrans
    (mapTwo .nodeCode (.refl _) fn)
  exact (nodeNumeral (Δ := Δ) 3 _).eqTrans (mapTwo .nodeCode (.refl _) ar)

def zeroRow (x : Term n) :
    Row Δ w (G.tail 0) (normalized 1 (quotedTerm (cons .one x)) zeroCode) := by
  let v := program (.zero 2)
  have e : Proof Δ (.eq (.binary termP (cons .one x) .zero) (taggedAt 1 (.numeral v))) :=
    (litEq x .zero).eqTrans (fixedBinary .nodeCode (program (Source.Quote.lit 1)) v)
  have lit := fixedSymbol (Δ := Δ) (.zero 2)
  have a := (mapTwo Symbol.valid e (.refl _)).eqTrans (tagOk 1 lit)
  have r := (tagRow (G.valid 0) 1 lit).cast (pairMove 1 (runMove e) (.refl _)).symmEq
  exact normalize G 1 (runGround a) (runGround lit) nilGround r
    ⟨_,equationRow (G.valid 0) (runOk w lit) (Assembly.literalOk w) (Template.Unfold.zero 2 args0)⟩

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked