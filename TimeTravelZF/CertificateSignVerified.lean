import TimeTravelZF.CertificateSignCasesAt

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

namespace Build
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}

def nodeCase (s i x : Term n) : Case s (cons i x) := by
  refine dispatch 0 i x (atomRule s x) ?_
  refine dispatch 1 _ x (negRule s x) ?_
  refine dispatch 2 _ x (unpack 2 x (bothRule s)) ?_
  refine dispatch 3 _ x (binderRule s x) ?_
  exact impossible (Bounds.overflow Bounds.formRows _ x)

def inductionStep : Prefix.Step test := by
  intro k Γ a s h
  refine encode (.impIntro ?_)
  let A := Guard s a
  have inputs : Proof (A :: Γ) A := .logical (.premise .zero)
  have nz : Proof (A :: Γ) (nonzeroTerm a) :=
    .impIntro (.impElim (PRA.under _ (needLive inputs.conjRight))
      ((mapOne formulaArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.formRows)))
  exact changeCase (PairRange.nonempty nz).symmEq (PRA.under _ h)
    inputs.conjLeft inputs.conjRight (nodeCase _ _ _)

def verified (a s : Term n) : Proof Δ (law a s) :=
  decode (Prefix.run _ inductionStep _ _)


def certificate (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (inForm i a)) :
    Row Δ w g (goal a) := by
  have l := pairFields.left (Γ := Δ) w g
  have r := pairFields.right (Γ := Δ) w g
  have c : Proof Δ (ready (pair w g)) :=
    (mapTwo Context.valid r l).eqTrans ctx
  have h := (verified a (pair w g)).impElim (.conjIntro c (exactWidth ok))
  exact ⟨run a (pair w g), h.eqTrans
    (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _)))⟩

end Build

end SignRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
