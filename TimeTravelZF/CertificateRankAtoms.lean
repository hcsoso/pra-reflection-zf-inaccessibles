import TimeTravelZF.CertificateRankConnectives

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

def atomicCase (ctx : Proof Δ (envOk w g)) (j : Nat) (hj : j = 6 ∨ j = 7)
    (le : Proof (n := 3) [] (lower (.numeral 7) (.numeral j)))
    (hx : Proof Δ (expression w x)) (r : Row Δ w g (normalized j (value a) x)) :
    Row Δ w g (goal a) := by
  have args : ∀ z, Proof Δ (expression w (headArgs (value a) x (target (costOf a)) z)) :=
    fun z => Fin.cases (valueOk a w) (Fin.cases hx
      (Fin.cases (numeralOk w (costOf a)) (fun k => Fin.elim0 k))) z
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (atomLaw j le)
  have e : Pattern.form (ClaimCode.Path.ArithmeticRead.direct
      (headArgs (value a) x (target (costOf a)))) (.eq (.var 0) (tagTerm j (.var 1))) =
      normalized j (value a) x := by
    rcases hj with rfl | rfl <;> rfl
  have z := r
  rw [← e] at z
  exact ⟨_,applyRow ctx (claimOk _ _ _) l.check z.check⟩

def equalCase (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 0) x y)))) :
    Row Δ w g (goal (cons .zero (split (.numeral 0) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.sameArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 0) x y)) q))
  have l := runOk w (quotedOk (unmask both.conjLeft))
  have r := runOk w (quotedOk (unmask both.conjRight))
  exact atomicCase ctx 6 (.inl rfl) (withinNext (withinSelf _)) (appTwo .pairCode l r)
    (equalRow (fromEnv ctx) q)

def lessCase (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 1) x y)))) :
    Row Δ w g (goal (cons .zero (split (.numeral 1) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.lessArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 1) x y)) q))
  have l := runOk w (quotedOk (unmask both.conjLeft))
  have r := runOk w (quotedOk (unmask both.conjRight))
  exact atomicCase ctx 7 (.inr rfl) (withinSelf _) (appTwo .pairCode l r)
    (lessRow (fromEnv ctx) q)

end RankRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
