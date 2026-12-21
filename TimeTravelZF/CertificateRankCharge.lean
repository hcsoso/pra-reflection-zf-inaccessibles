import TimeTravelZF.CertificateRankVerified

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

open AnswerCode.Route.Enumeration (reserveAt)
open AnswerCode.Route.Compiler (permitted)
open AllowanceRead (call)
variable {r : Term n}

def chargeLaw : Proof (n := 3) [] (.imp
    (lower (.var 0) (.unary .succ (.unary .succ (.var 1))))
    (.imp (lower (.var 1) (rank (.var 2)))
      (lower (.var 0) (.unary .succ (.unary .succ (rank (.var 2))))))) :=
  .impIntro (.impIntro (extendBound (.logical (.premise (.succ .zero)))
    (incBound (incBound (.logical (.premise .zero))))))

def twoSteps (a : Term n) : Proof Δ (.eq (target (reserveAt a))
    (successorCode (successorCode (target (costOf a))))) :=
  (numeralStep _).eqTrans (ClaimCode.Path.unaryMove .succ (numeralStep _))

def charge (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t))
    (ok : Proof Δ (permitted r x a i)) :
    Row Δ w g (bound (call (.binary Fuel.allowance r x) t)
      (successorCode (successorCode (grade (value a))))) := by
  let available := NumeralOrder.pay ctx ht ok
  let depth := Build.certificate ctx ok.conjRight.conjRight.conjLeft
  have first := applicationOk (Fuel.allowanceOk r x) (consArgs ht (nilArgs w))
  have args : ∀ j, Proof Δ (expression w (headArgs (call (.binary Fuel.allowance r x) t)
      (target (costOf a)) (value a) j)) :=
    fun j => Fin.cases first (Fin.cases (numeralOk w (costOf a))
      (Fin.cases (valueOk a w) (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) chargeLaw
  let payment := available.cast (Build.rightMove (twoSteps a) _)
  have out := boundOk first (appOne .succ (appOne .succ (appOne gradeCode (valueOk a w))))
  have mid := arrowOk (claimOk w a (costOf a)) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check payment.check) depth.check⟩

end RankRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
