import TimeTravelZF.CertificateMixedScope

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
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


open ObjectWalk
open ClaimCode.Path.ArithmeticRead (direct)

open TreeScan.Travel.Inputs.Archive TreeScan.Travel.Inputs.Archive.Links
open TreeScan.Travel (mapped)
open CleanRead.Build (width context board leftEnv rightEnv ready args)
variable {f g : Term n}

open TreeScan TreeScan.Library Script.Scan TreeScan.Travel.Agreement.ProofTree.Depth
open NumericBridge (changeCompare testCompare)

def atomPair {j : Nat} (lo : 5 < j+1) (hi : j+1 < 8)
    (e : Proof Δ (.eq v (tagTerm (j+1) a))) : Proof Δ (atPair q v s x y) :=
  .impIntro (.conjIntro (testCompare lo hi (PRA.under _ e) (.logical (.premise .zero)))
    (testCompare lo hi (PRA.under _ e) (.logical (.premise .zero))))

def negPair (e : Proof Δ (.eq v (tagTerm 8 a)))
    (h : Proof Δ (checkAt a s x y)) (same : Proof Δ (compatible q v)) :
    Proof Δ (Joint.valid q v s x y) := by
  have raw := Links.join same (Links.formulaEq e)
  have eq := tagShape (Inspect.expose raw)
  have body := Links.join (Links.peel raw (headEq _ _)) (Links.formulaEq (tailEq _ _))
  have child := applyAt h body
  exact .conjIntro (changeCompare eq.symmEq e.symmEq (Pass.negate child.conjLeft))
    (changeCompare eq.symmEq e.symmEq (Pass.negate child.conjRight))

def bindPair (e : Proof Δ (.eq v (tagTerm 11 a)))
    (h : Proof Δ (checkAt a s x y)) (same : Proof Δ (compatible q v)) :
    Proof Δ (Joint.valid q v s x y) := by
  have raw := Links.join same (Links.formulaEq e)
  have eq := Cert.Transport.numberTag (Inspect.expose raw)
  have body := Signature.unbindNumber (Links.join (Links.formulaEq eq.symmEq) raw)
  have child := applyAt h body
  exact .conjIntro (changeCompare eq.symmEq e.symmEq (Pass.quantifyNumber child.conjLeft))
    (changeCompare eq.symmEq e.symmEq (Pass.quantifyNumber child.conjRight))

def bothPair (e : Proof Δ (.eq v (joinCode 9 a b)))
    (l : Proof Δ (checkAt a s x y)) (r : Proof Δ (checkAt b s x y))
    (same : Proof Δ (compatible q v)) : Proof Δ (Joint.valid q v s x y) := by
  have raw := Links.join same (Links.formulaEq e)
  have eq := Cert.exposePair (Inspect.expose (j := 9) raw)
  have both := Cert.ordered (Links.join (Links.formulaEq eq.symmEq) raw)
  have left := applyAt l both.conjLeft
  have right := applyAt r both.conjRight
  exact .conjIntro
    (changeCompare eq.symmEq e.symmEq (Pass.combine left.conjLeft right.conjLeft))
    (changeCompare eq.symmEq e.symmEq (Pass.combine left.conjRight right.conjRight))

end Build
end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked