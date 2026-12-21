import TimeTravelZF.CertificateSignLaws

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


namespace SignRead
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open TreeScan (tagTerm joinCode replaceBound extendBound incBound capMax maxBounds)
open TreeScan.Travel.Denials (rank negRank pairRank binderRank)
open TreeScan.Travel.Inputs.Archive.Links (Signature.atom)
open NumeralOrder (bound boundOk liftBound leftMove)
open AllowanceRead (target)
open AnswerCode.Route.Enumeration (costOf costAtom costNeg costBind costPair)
open ClaimCode.Operand (fourOk sixOk)

open Inaccessible.Induction.Provenance (notObject)
open TreeScan.Travel.Inputs.Archive (Links.negShape Links.headShape)
open ClaimCode.Path.ArithmeticRead (direct)
open Pattern (form)

def binderCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (cons (.numeral 3) a)))
    (_ : Row Δ w g (goal a)) : Row Δ w g (goal (cons (.numeral 3) a)) :=
  plainCase ctx 11 (by decide) (valueOk a w) (exRow (fromEnv ctx) (needLive h))

def pairCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (split (.numeral 2) a b)))
    (_ : Row Δ w g (goal a)) (_ : Row Δ w g (goal b)) :
    Row Δ w g (goal (split (.numeral 2) a b)) :=
  plainCase ctx 9 (by decide) (appTwo .pairCode (valueOk a w) (valueOk b w))
    (andRow (fromEnv ctx) (needLive h))

def equalCase (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 0) x y)))) :
    Row Δ w g (goal (cons .zero (split (.numeral 0) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.sameArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 0) x y)) q))
  have l := runOk w (quotedOk (unmask both.conjLeft))
  have r := runOk w (quotedOk (unmask both.conjRight))
  exact plainCase ctx 6 (by decide) (appTwo .pairCode l r)
    (equalRow (fromEnv ctx) q)

def lessCase (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 1) x y)))) :
    Row Δ w g (goal (cons .zero (split (.numeral 1) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.lessArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 1) x y)) q))
  have l := runOk w (quotedOk (unmask both.conjLeft))
  have r := runOk w (quotedOk (unmask both.conjRight))
  exact plainCase ctx 7 (by decide) (appTwo .pairCode l r)
    (lessRow (fromEnv ctx) q)

end SignRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
