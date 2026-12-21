
import TimeTravelZF.CertificateMixedTemplates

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
set_option maxHeartbeats 2000000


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

open Translation (leftAt rightAt)
def atomicBranch (f : Program 5) :=
  call f W (leftCode.apply₁ (rhs Target.raw)) X (rightCode.apply₁ (rhs Target.raw)) X
def unaryBranch (f : Program 5) := call f W Target.raw (fetch Target.raw W) X X
def step := choose 0 (ifZero.apply₃ (lhs Target.raw) (atomicBranch sameTemplate.programOf)
    (atomicBranch lessTemplate.programOf))
  (choose 1 (unaryBranch negativeTemplate.programOf)
    (choose 2 (call bothTemplate.programOf W Target.l (fetch Target.l W) Target.r (fetch Target.r W))
      (unaryBranch existsAtTemplate.programOf)))
def run (a e : Term n) := Term.binary (scan step) a e

def atomEq (f : Program 5) (i a b e : Term n) :
    let t := cons .zero (split i a b)
    Proof Δ (gets step (atomicBranch f) t e (.app f (five e a t b t))) := by
  have h := sourceAt (Δ := Δ) step (cons .zero (split i a b)) e
  have r := MP.right (MP.right h)
  exact callEq _ (depthAt _ _ _) ((unaryComp .leftCode _ _ r).eqTrans (pairFields.left _ _))
    h ((unaryComp .rightCode _ _ r).eqTrans (pairFields.right _ _)) h

def sameEq (a b e : Term n) :
    let t := cons .zero (split (.numeral 0) a b)
    Proof Δ (.eq (run t e) (.app sameTemplate.programOf (five e a t b t))) := by
  have h := sourceAt (Δ := Δ) step (cons .zero (split (.numeral 0) a b)) e
  exact (unfoldAt step _ e).eqTrans (branchHit _ 0
    (takeZero _ _ _ _ (MP.left (MP.right h)) (atomEq _ _ _ _ _)))

def lessEq (a b e : Term n) :
    let t := cons .zero (split (.numeral 1) a b)
    Proof Δ (.eq (run t e) (.app lessTemplate.programOf (five e a t b t))) := by
  have h := sourceAt (Δ := Δ) step (cons .zero (split (.numeral 1) a b)) e
  exact (unfoldAt step _ e).eqTrans (branchHit _ 0
    (takeSucc _ _ _ _ (MP.left (MP.right h)) (atomEq _ _ _ _ _)))

def negativeEq (a e : Term n) :
    let t := cons .one a
    Proof Δ (.eq (run t e) (.app negativeTemplate.programOf (five e a (run a e) t t))) := by
  have h := sourceAt (Δ := Δ) step (cons .one a) e
  refine (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _
    (branchHit _ 1 ?_))
  exact callEq _ (depthAt _ _ _) (MP.right h) (fromTail _ _ _ _) h h

def existsAtEq (a e : Term n) :
    let t := cons (.numeral 3) a
    Proof Δ (.eq (run t e) (.app existsAtTemplate.programOf (five e a (run a e) t t))) := by
  have h := sourceAt (Δ := Δ) step (cons (.numeral 3) a) e
  refine (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
  exact callEq _ (depthAt _ _ _) (MP.right h) (fromTail _ _ _ _) h h

def bothEq (a b e : Term n) :
    let t := split (.numeral 2) a b
    Proof Δ (.eq (run t e) (.app bothTemplate.programOf (five e a (run a e) b (run b e)))) := by
  refine (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact callEq _ (depthAt _ _ _) (leftAt _ _ _ _ _) (fromLeft _ _ _ _ _)
    (rightAt _ _ _ _ _) (fromRight _ _ _ _ _)

end Build

end MixedRead
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
