import TimeTravelZF.CertificatePathStepCode

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Traverse
open Translation (split fromTail fromLeft fromRight leftAt rightAt)
variable {e : Term n} {back : Bool}

def binaryBranch (back : Bool) (f : Program 2) :=
  call (doubleP back f) W Target.l (fetch Target.l W) Target.r (fetch Target.r W)

def step (back : Bool) :=
  choose 0 (call (leafP back) W Target.raw X X X)
    (choose 1 (call constantP W X X X X)
      (choose 2 (call (singleP back) W Target.raw (fetch Target.raw W) X X)
        (choose 3 (binaryBranch back .add) (binaryBranch back .mul))))

def run (back : Bool) (a e : Term n) := Term.binary (scan (step back)) a e

def varEq (back : Bool) (i e : Term n) :
    Proof Δ (.eq (run back (ref i) e) (leaf back e i)) := by
  let s := step back
  have h := sourceAt (Δ := Δ) s (ref i) e
  refine (unfoldAt s _ e).eqTrans (branchHit _ 0 ?_)
  exact (callEq _ (depthAt _ _ _) (MP.right h) h h h).eqTrans (leafEq _ _ _ _ _ _)

def zeroEq (back : Bool) (e : Term n) :
    Proof Δ (.eq (run back (cons .one .zero) e) (constant e)) := by
  let s := step back
  have h := sourceAt (Δ := Δ) s (cons .one .zero) e
  refine (unfoldAt s _ e).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact (callEq _ (depthAt _ _ _) h h h h).eqTrans (constantEq _ _ _ _ _)

def succEq (back : Bool) (a e : Term n) :
    Proof Δ (.eq (run back (cons (.numeral 2) a) e) (single back e a (run back a e))) := by
  let s := step back
  have h := sourceAt (Δ := Δ) s (cons (.numeral 2) a) e
  refine (unfoldAt s _ e).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact (callEq _ (depthAt _ _ _) (MP.right h) (fromTail _ _ _ _) h h).eqTrans
    (singleEq _ _ _ _ _ _)

def binaryEqAt (back : Bool) (f : Program 2) (i a b e : Term n) :
    Proof Δ (gets (step back) (binaryBranch back f) (split i a b) e
      (double back f e a (run back a e) b (run back b e))) :=
  (callEq _ (depthAt _ _ _) (leftAt _ _ _ _ _) (fromLeft _ _ _ _ _)
    (rightAt _ _ _ _ _) (fromRight _ _ _ _ _)).eqTrans (doubleEq _ _ _ _ _ _ _)

def addEq (back : Bool) (a b e : Term n) :
    Proof Δ (.eq (run back (split (.numeral 3) a b) e)
      (double back .add e a (run back a e) b (run back b e))) :=
  (unfoldAt (step back) _ e).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchHit _ 3 (binaryEqAt _ _ _ _ _ _)))))

def mulEq (back : Bool) (a b e : Term n) :
    Proof Δ (.eq (run back (split (.numeral 4) a b) e)
      (double back .mul e a (run back a e) b (run back b e))) :=
  (unfoldAt (step back) _ e).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchSkip (i := 3) (by decide) _ (binaryEqAt _ _ _ _ _ _)))))

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path