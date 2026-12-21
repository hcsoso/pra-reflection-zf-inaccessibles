import TimeTravelZF.CertificateNumeralOrderCorrect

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


namespace NumeralOrder
open Template (Row Ambient pairMove)
open Walk (Action)
open AnswerCode.Route.Service (numeralStep)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p t : Term n}

open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)

open AllowanceRead (target call)
open AnswerCode.Route.Enumeration (reserveAt costOf costAtPosition)
open AnswerCode.Route.Compiler (permitted)
variable {r : Term n}

def transportLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (lower (.var 1) (.var 2)) (lower (.var 0) (.var 2)))) := by
  refine .impIntro (.impIntro ?_)
  exact TreeScan.replaceBound (Proof.symmEq (.logical (.premise (.succ .zero)))) (.refl _)
    (.logical (.premise .zero))

def pay (ctx : Proof Δ (envOk w g)) (ht : Proof Δ (expression w t))
    (ok : Proof Δ (permitted r x a i)) :
    Row Δ w g (bound (call (.binary Fuel.allowance r x) t) (target (reserveAt a))) := by
  have le := costAtPosition ok.conjRight.conjLeft (Bounds.initial ok.conjLeft)
    ok.conjRight.conjRight.conjLeft
  let hi := reserveAt x
  let lo := reserveAt a
  have cmp := liftBound ctx (TreeScan.incBound (TreeScan.incBound le))
  have eq := AllowanceRead.allowanceRow ctx ht r x
  have first := applicationOk (Fuel.allowanceOk r x) (consArgs ht (nilArgs w))
  have args : ∀ j, Proof Δ (expression w (headArgs (call (.binary Fuel.allowance r x) t)
      (target hi) (target lo) j)) :=
    fun j => Fin.cases first (Fin.cases (numeralOk w hi)
      (Fin.cases (numeralOk w lo) (fun k => Fin.elim0 k))) j
  let l := Template.Standard.applyFixed (directValid args) (fromEnv ctx) transportLaw
  have out := boundOk first (numeralOk w lo)
  have mid := arrowOk (boundOk (numeralOk w hi) (numeralOk w lo)) out
  exact ⟨_,applyRow ctx out (applyRow ctx mid l.check eq.check) cmp.check⟩

end NumeralOrder
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
