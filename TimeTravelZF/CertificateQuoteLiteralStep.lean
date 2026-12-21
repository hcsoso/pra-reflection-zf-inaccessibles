import TimeTravelZF.CertificateQuoteLiteralHead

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


namespace Literal
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

def advance (i p w g : Term n) :=
  replacement w g (pattern i) (target i) p (row w g (unfolded i) 8 (.numeral 2))

def advanceOk (ctx : Proof Δ (envOk w g)) (h : Proof Δ (Assembly.checked p w g (goal i))) :
    Proof Δ (Assembly.checked (advance i p w g) w g (goal (.unary .succ i))) := by
  have l := sourceOk (Δ := Δ) w (.unary .succ i)
  have r := appOne .succ (sourceOk (Δ := Δ) w i)
  have e := equationRow ctx l r (sourceNext i)
  have v : Proof Δ (expression (.unary .succ w) (Walk.var 0)) :=
    variableOk (withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w))))
  have pat : Proof Δ (well (.unary .succ w) (pattern i)) :=
    equalsOk (sourceOk _ _) (appOne .succ v)
  have code := instantiate (Δ := Δ) i (source i)
  have inner := e.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) code.symmEq))
  have out := instantiate (Δ := Δ) i (target i)
  have wellOut := Translation.moveWell out (equalsOk l (appOne .succ (numeralOk w i)))
  have res := replaceRow ctx pat wellOut h inner
  have last := out.eqTrans (pairMove 1 (.refl _) (numeralStep i).symmEq)
  exact res.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) last))

end Literal

end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked