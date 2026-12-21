import TimeTravelZF.CertificateRankLaws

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
set_option maxHeartbeats 80000


namespace RankRead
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

def argsOk (w a b i : Term n) :
    ∀ j, Proof Δ (expression w (headArgs (value a) (value b) (target i) j)) :=
  fun j => Fin.cases (valueOk a w) (Fin.cases (valueOk b w)
    (Fin.cases (numeralOk w i) (fun k => Fin.elim0 k))) j

def negativeCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (cons .one a)))
    (r : Row Δ w g (goal a)) : Row Δ w g (goal (cons .one a)) := by
  let u := cons .one a
  let tag := negRow (fromEnv ctx) (needLive h)
  let l := Template.Standard.applyFixed (directValid (argsOk w u a (costOf a))) (fromEnv ctx) negLaw
  have out := boundOk (appOne .succ (numeralOk (Δ := Δ) w (costOf a)))
    (appOne gradeCode (valueOk u w))
  have mid := arrowOk (claimOk w a (costOf a)) out
  have e := (mapOne Target.numerals (costNeg (Δ := Δ) a)).eqTrans (numeralStep _)
  exact Row.cast ⟨_,applyRow ctx out (applyRow ctx mid l.check tag.check) r.check⟩
    (leftMove e.symmEq _)

def binderCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (cons (.numeral 3) a)))
    (r : Row Δ w g (goal a)) : Row Δ w g (goal (cons (.numeral 3) a)) := by
  let u := cons (.numeral 3) a
  let tag := exRow (fromEnv ctx) (needLive h)
  let l := Template.Standard.applyFixed (directValid (argsOk w u a (costOf a))) (fromEnv ctx) bindLaw
  have out := claimOk (Δ := Δ) w u (costOf a)
  have mid := arrowOk (claimOk w a (costOf a)) out
  exact Row.cast ⟨_,applyRow ctx out (applyRow ctx mid l.check tag.check) r.check⟩
    (leftMove (mapOne Target.numerals (costBind a).symmEq) _)


def pairPremise (x a b i : Term n) :=
  Pattern.form (ClaimCode.Path.ArithmeticRead.direct (ClaimCode.Operand.four x a b i))
    (.eq (.var 0) (joinCode 9 (.var 1) (.var 2)))

theorem pairPremiseEq (x a b i : Term n) : pairPremise x a b i =
    normalized 9 x (combine (program .pairCode) a b) := by
  change equals x (Translation.bin (program .nodeCode)
    (Pattern.expr (ClaimCode.Operand.four x a b i) (.numeral 9))
    (Translation.bin (program .pairCode) a b)) = _
  rfl

def merge (ctx : Proof Δ (envOk w g)) (tag : Row Δ w g (normalized 9 (value x) (pairValue a b)))
    (l : Row Δ w g (claim a i)) (r : Row Δ w g (claim b i)) :
    Row Δ w g (claim x i) := by
  have args := fourOk (Δ := Δ) (valueOk x w) (valueOk a w) (valueOk b w) (numeralOk w i)
  let z := Template.Standard.applyFixed (directValid args) (fromEnv ctx) andLaw
  have premise : Row Δ w g (pairPremise (value x) (value a) (value b) (target i)) := by
    rw [pairPremiseEq]
    exact tag
  have out := claimOk (Δ := Δ) w x i
  have right := arrowOk (claimOk w b i) out
  have left := arrowOk (claimOk w a i) right
  exact ⟨_,applyRow ctx out (applyRow ctx right (applyRow ctx left z.check premise.check)
    l.check) r.check⟩

def pairCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (split (.numeral 2) a b)))
    (l : Row Δ w g (goal a)) (r : Row Δ w g (goal b)) :
    Row Δ w g (goal (split (.numeral 2) a b)) := by
  have hi := maxBounds (Δ := Δ) (costOf a) (costOf b)
  exact merge ctx (andRow (fromEnv ctx) (needLive h))
    (widen ctx (replaceBound (costPair a b).symmEq (.refl _) hi.conjLeft) l)
    (widen ctx (replaceBound (costPair a b).symmEq (.refl _) hi.conjRight) r)

end RankRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
