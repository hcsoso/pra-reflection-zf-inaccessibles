import TimeTravelZF.CertificateOperandTemplates

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

namespace Compute
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Path.ArithmeticRead.Traverse (call callEq five firstArg lastArg)
open Translation (fromTail fromLeft fromRight leftAt rightAt)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
variable {e s q : Term n}

open Recover (ref)
def binaryBranch (f : Program 5) :=
  call f W Target.l (fetch Target.l W) Target.r (fetch Target.r W)

def step :=
  choose 0 (call leafTemplate.programOf W Target.raw X X X)
    (choose 1 (call constantTemplate.programOf W X X X X)
      (choose 2 (call singleTemplate.programOf W Target.raw (fetch Target.raw W) X X)
        (choose 3 (binaryBranch addTemplate.programOf) (binaryBranch mulTemplate.programOf))))

def run (a e : Term n) := Term.binary (scan step) a e

def varEq (i e : Term n) :
    Proof Δ (.eq (run (ref i) e) (.app leafTemplate.programOf (five e i (ref i) (ref i) (ref i)))) := by
  have h := sourceAt (Δ := Δ) step (ref i) e
  refine (unfoldAt step _ e).eqTrans (branchHit _ 0 ?_)
  exact callEq _ (depthAt _ _ _) (MP.right h) h h h

def zeroEq (e : Term n) :
    let t := cons .one (.zero (n := n))
    Proof Δ (.eq (run t e) (.app constantTemplate.programOf (five e t t t t))) := by
  have h := sourceAt (Δ := Δ) step (cons .one .zero) e
  refine (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact callEq _ (depthAt _ _ _) h h h h

def succEq (a e : Term n) :
    let t := cons (.numeral 2) a
    Proof Δ (.eq (run t e) (.app singleTemplate.programOf (five e a (run a e) t t))) := by
  have h := sourceAt (Δ := Δ) step (cons (.numeral 2) a) e
  refine (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact callEq _ (depthAt _ _ _) (MP.right h) (fromTail _ _ _ _) h h

def binaryEqAt (f : Program 5) (i a b e : Term n) :
    Proof Δ (gets step (binaryBranch f) (split i a b) e
      (.app f (five e a (run a e) b (run b e)))) :=
  callEq _ (depthAt _ _ _) (leftAt _ _ _ _ _) (fromLeft _ _ _ _ _)
    (rightAt _ _ _ _ _) (fromRight _ _ _ _ _)

def addEq (a b e : Term n) :
    Proof Δ (.eq (run (split (.numeral 3) a b) e)
      (.app addTemplate.programOf (five e a (run a e) b (run b e)))) :=
  (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchHit _ 3 (binaryEqAt _ _ _ _ _)))))

def mulEq (a b e : Term n) :
    Proof Δ (.eq (run (split (.numeral 4) a b) e)
      (.app mulTemplate.programOf (five e a (run a e) b (run b e)))) :=
  (unfoldAt step _ e).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchSkip (i := 3) (by decide) _ (binaryEqAt _ _ _ _ _)))))

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode