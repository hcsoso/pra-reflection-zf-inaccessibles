import TimeTravelZF.CertificateAllowanceMachine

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


namespace AllowanceRead
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

def correctRow (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t)) (i : Term n) :
    Row Δ w g (goal i t) := by
  let B := ready (rise w) (rise g) (rise t)
  let A := Formula.imp B (valid (.var 0) (rise w) (rise g) (rise t))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.eq _ _)) ?_ ?_
    · simp only [A,B,Formula.instantiate,Formula.subst,subReady,subValid,
        dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (baseValid (.logical (.premise .zero)))
    · simp only [A,B,atSuccessor,Formula.subst,subReady,subValid,
        stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      have hyp : Proof (B :: A :: Δ.map Formula.weaken) A := .logical (.premise (.succ .zero))
      exact stepValid (.logical (.premise .zero)) (hyp.impElim (.logical (.premise .zero)))
  refine ⟨build i w g t,?_⟩
  have e := Proof.allElim i all
  simp only [A,B,Formula.instantiate,Formula.subst,subReady,subValid,
    dropRise,Term.subst,Fin.cases_zero] at e
  exact e.impElim (.conjIntro ctx ht)

open AnswerCode.Route.Compiler (permitted)
open AnswerCode.Route.Enumeration (costOf reserveAt unused fundingAt actualLimit)
variable {r : Term n}

def allowanceRow (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t)) (r x : Term n) :
    Row Δ w g (equals (call (.binary Fuel.allowance r x) t) (target (reserveAt x))) :=
  (correctRow ctx ht (reserveAt x)).cast (pairMove 1 (move (actualLimit r x).symmEq t) (.refl _))

def bodyRow (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t))
    (ok : Proof Δ (permitted r x a i)) :
    Row Δ w g (equals (call (.binary Fuel.allowance r x) t)
      (target (.binary .add (reserveAt a) (unused x a)))) :=
  (correctRow ctx ht (.binary .add (reserveAt a) (unused x a))).cast
    (pairMove 1 (move (fundingAt ok).symmEq t) (.refl _))

end AllowanceRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
