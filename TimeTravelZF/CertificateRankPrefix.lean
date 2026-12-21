import TimeTravelZF.CertificateRankScan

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

namespace Build
open TreeScan.Travel (fst snd pair)
open ClaimCode.Path.ArithmeticRead.Traverse (call callEq five)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (arity exactWidth)
open ClaimCode.Path.ArithmeticRead.Logic (Atomic.parts Atomic.tagLimit)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
open Target (choose)
variable {e s q : Term n}


open TreeScan.Travel.Inputs (Test.code Test.correct)

def result (a e : Term n) := done e a (run a e)
def law (a e : Term n) := Formula.imp (Guard e a) (result a e)
def schema := law (.var (n := 2) 0) (.var 1)
def test := Descent.normalize (TreeScan.Travel.Inputs.Test.code schema)
def prior (a e : Term n) := Prefix.below test a e

theorem plain : QuantifierFree schema :=
  .imp (.conj (.eq _ _)
    (.imp (.eq _ _) .falsum)) (.eq _ _)

theorem specialized (a e : Term n) : schema.subst (slots a e) = law a e := by
  simp only [schema,law,result,Formula.subst,subGuard,subDone,run,Term.subst_binary,Term.subst]
  rfl

def encode (h : Proof Δ (law a e)) : Proof Δ (Prefix.holds test a e) := by
  rw [← specialized] at h
  exact give ((TreeScan.Travel.Inputs.Test.correct _ plain).give h)

def decode (h : Proof Δ (Prefix.holds test a e)) : Proof Δ (law a e) := by
  rw [← specialized]
  exact (TreeScan.Travel.Inputs.Test.correct _ plain).take (take h)

def use (h : Proof Δ (prior a e)) (v : Proof Δ (ready e))
    (lt : Proof Δ (lower a (.unary .succ b))) (ok : Proof Δ (inForm i b)) :
    Proof Δ (result b e) :=
  (decode (Prefix.get _ h lt)).impElim (.conjIntro v (exactWidth ok))

def codeEq (h : Proof Δ (.eq p q)) (r : Proof Δ (done e a q)) :
    Proof Δ (done e a p) :=
  (mapOne (course Base.proofStep) h).eqTrans r


def rightMove (h : Proof Δ (.eq x y)) (t : Term n) :
    Proof Δ (.eq (bound t x) (bound t y)) := by
  have e : Proof Δ (.eq (Translation.bin (program .sub) t x) (Translation.bin (program .sub) t y)) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (.refl _)))))
  exact pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (mapTwo .nodeCode e (.refl _)))))) (.refl _)

def outputEq (h : Proof Δ (.eq a b)) : Proof Δ (.eq (goal a) (goal b)) :=
  (leftMove (mapOne Target.numerals (AnswerCode.Route.Enumeration.costMove h)) _).eqTrans
    (rightMove (ClaimCode.Path.unaryMove gradeCode (runMove (mapOne generator h))) _)

def move (h : Proof Δ (.eq a b)) (v : Proof Δ (result b e)) : Proof Δ (result a e) :=
  codeEq (mapTwo (scan step) h (.refl e))
    (v.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (outputEq h).symmEq)))

end Build

end RankRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
