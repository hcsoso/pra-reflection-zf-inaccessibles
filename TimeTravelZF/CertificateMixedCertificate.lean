
import TimeTravelZF.CertificateMixedVerified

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
set_option maxHeartbeats 1800000


namespace MixedRead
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

namespace Build
open CleanRead.Build (width board leftEnv rightEnv ready args)
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


open ClaimCode.Path.ArithmeticRead (direct)
def pack (w g s x y : Term n) := pair (pair w g) (pair s (pair x y))

def visible (a s x y : Term n) : Term n :=
  Pattern.form (direct (Fin.cases (value a) (Fin.cases s (Fin.cases x (Fin.cases y Fin.elim0))))) schemaAt

def certificate (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (inForm i a))
    (hs : Proof Δ (expression w s)) (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y)) : Row Δ w g (visible a s x y) := by
  let e := pack w g s x y
  have l := pairFields.left (Γ := Δ) (pair w g) (pair s (pair x y))
  have r := pairFields.right (Γ := Δ) (pair w g) (pair s (pair x y))
  have W : Proof Δ (.eq (width e) w) :=
    (mapOne .leftCode l).eqTrans (pairFields.left w g)
  have G : Proof Δ (.eq (CleanRead.Build.context e) g) :=
    (mapOne .rightCode l).eqTrans (pairFields.right w g)
  have S : Proof Δ (.eq (board e) s) :=
    (mapOne .leftCode r).eqTrans (pairFields.left s (pair x y))
  have xy := (mapOne .rightCode r).eqTrans (pairFields.right s (pair x y))
  have X : Proof Δ (.eq (leftEnv e) x) :=
    (mapOne .leftCode xy).eqTrans (pairFields.left x y)
  have Y : Proof Δ (.eq (rightEnv e) y) :=
    (mapOne .rightCode xy).eqTrans (pairFields.right x y)
  have h : Proof Δ (ready e) :=
    .conjIntro ((mapTwo Context.valid G W).eqTrans ctx)
      (.conjIntro ((mapTwo Expression.valid S W).eqTrans hs)
        (.conjIntro ((mapTwo Expression.valid X W).eqTrans hx)
          ((mapTwo Expression.valid Y W).eqTrans hy)))
  have v := (verified a e).impElim (.conjIntro h (exactWidth ok))
  have u : Proof Δ (.eq (goal e a) (visible a s x y)) := by
    apply ClaimCode.Operand.Closure.Archive.Descent.sameDirect
    intro j
    exact Fin.cases (.refl (value a))
      (Fin.cases S (Fin.cases X (Fin.cases Y (fun k => Fin.elim0 k)))) j
  exact ⟨run a e, v.eqTrans (mapTwo .nodeCode W (mapTwo .nodeCode G u))⟩

end Build
end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
