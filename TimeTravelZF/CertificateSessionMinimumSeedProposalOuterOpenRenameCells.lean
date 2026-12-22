import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenShift
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

namespace Elevate
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open Translation (lhsLt rhsLt)
open Indexed (W fetch)
open Substitution (lift)
open Opening (R C Rmap Cmap)
open Target (l r)
open RenameCode (shift)
variable {x y a b d m i j w z k u v : Term n} {p q s : Program 2} {f g : Program 3}
attribute [local irreducible] Arithmetic.Certificate.program
set_option maxHeartbeats 140000

def run0 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 0 x y) d) (joinCode 0 (bump d x) (bump d y))) := by
  refine (expose _ _).eqTrans (hit 0 (MP.left (src _ _)) _ ?_)
  exact wrap 0 (joined (shiftEq (left _ _ _ _)) (shiftEq (right _ _ _ _)))

def run1 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 1 x y) d) (joinCode 1 (bump d x) (bump d y))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 1) (by decide) _ (hit 1 (MP.left (src _ _)) _ ?_))
  exact wrap 1 (joined (shiftEq (left _ _ _ _)) (shiftEq (right _ _ _ _)))

def run2 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 2 x y) d) (joinCode 2 (bump d x) (bump d y))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 2) (by decide) _ (skip (i := 1) (j := 2) (by decide) _ (hit 2 (MP.left (src _ _)) _ ?_)))
  exact wrap 2 (joined (shiftEq (left _ _ _ _)) (shiftEq (right _ _ _ _)))

def run3 (x d : Term n) :
    Proof Δ (.eq (run (tagTerm 3 x) d) (tagTerm 3 (bump d x))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 3) (by decide) _ (skip (i := 1) (j := 3) (by decide) _ (skip (i := 2) (j := 3) (by decide) _ (hit 3 (MP.left (src _ _)) _ ?_))))
  exact wrap 3 (shiftEq (body _ _ _))

def run4 (x d : Term n) :
    Proof Δ (.eq (run (tagTerm 4 x) d) (tagTerm 4 (bump d x))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 4) (by decide) _ (skip (i := 1) (j := 4) (by decide) _ (skip (i := 2) (j := 4) (by decide) _ (skip (i := 3) (j := 4) (by decide) _ (hit 4 (MP.left (src _ _)) _ ?_)))))
  exact wrap 4 (shiftEq (body _ _ _))

def run5 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 5 x y) d) (joinCode 5 x (bump d y))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 5) (by decide) _ (skip (i := 1) (j := 5) (by decide) _ (skip (i := 2) (j := 5) (by decide) _ (skip (i := 3) (j := 5) (by decide) _ (skip (i := 4) (j := 5) (by decide) _ (hit 5 (MP.left (src _ _)) _ ?_))))))
  exact wrap 5 (joined (liftEq (left _ _ _ _)) (shiftEq (right _ _ _ _)))

def run6 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 6 x y) d) (joinCode 6 x y)) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 6) (by decide) _ (skip (i := 1) (j := 6) (by decide) _ (skip (i := 2) (j := 6) (by decide) _ (skip (i := 3) (j := 6) (by decide) _ (skip (i := 4) (j := 6) (by decide) _ (skip (i := 5) (j := 6) (by decide) _ (hit 6 (MP.left (src _ _)) _ ?_)))))))
  exact wrap 6 (liftEq (body _ _ _))

def run7 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 7 x y) d) (joinCode 7 x y)) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 7) (by decide) _ (skip (i := 1) (j := 7) (by decide) _ (skip (i := 2) (j := 7) (by decide) _ (skip (i := 3) (j := 7) (by decide) _ (skip (i := 4) (j := 7) (by decide) _ (skip (i := 5) (j := 7) (by decide) _ (skip (i := 6) (j := 7) (by decide) _ (hit 7 (MP.left (src _ _)) _ ?_))))))))
  exact wrap 7 (liftEq (body _ _ _))

def run8 (x d : Term n) :
    Proof Δ (.eq (run (tagTerm 8 x) d) (tagTerm 8 (run x d))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 8) (by decide) _ (skip (i := 1) (j := 8) (by decide) _ (skip (i := 2) (j := 8) (by decide) _ (skip (i := 3) (j := 8) (by decide) _ (skip (i := 4) (j := 8) (by decide) _ (skip (i := 5) (j := 8) (by decide) _ (skip (i := 6) (j := 8) (by decide) _ (skip (i := 7) (j := 8) (by decide) _ (hit 8 (MP.left (src _ _)) _ ?_)))))))))
  exact wrap 8 (Elevate.tail _ _ _)

def run9 (x y d : Term n) :
    Proof Δ (.eq (run (joinCode 9 x y) d) (joinCode 9 (run x d) (run y d))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 9) (by decide) _ (skip (i := 1) (j := 9) (by decide) _ (skip (i := 2) (j := 9) (by decide) _ (skip (i := 3) (j := 9) (by decide) _ (skip (i := 4) (j := 9) (by decide) _ (skip (i := 5) (j := 9) (by decide) _ (skip (i := 6) (j := 9) (by decide) _ (skip (i := 7) (j := 9) (by decide) _ (skip (i := 8) (j := 9) (by decide) _ (hit 9 (MP.left (src _ _)) _ ?_))))))))))
  exact wrap 9 (joined (leftChild _ _ _ _) (rightChild _ _ _ _))

def run10 (x d : Term n) :
    Proof Δ (.eq (run (tagTerm 10 x) d) (tagTerm 10 (run x (.unary .succ d)))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 10) (by decide) _ (skip (i := 1) (j := 10) (by decide) _ (skip (i := 2) (j := 10) (by decide) _ (skip (i := 3) (j := 10) (by decide) _ (skip (i := 4) (j := 10) (by decide) _ (skip (i := 5) (j := 10) (by decide) _ (skip (i := 6) (j := 10) (by decide) _ (skip (i := 7) (j := 10) (by decide) _ (skip (i := 8) (j := 10) (by decide) _ (skip (i := 9) (j := 10) (by decide) _ (hit 10 (MP.left (src _ _)) _ ?_)))))))))))
  exact wrap 10 (deeper _ _ _)

def run11 (x d : Term n) :
    Proof Δ (.eq (run (tagTerm 11 x) d) (tagTerm 11 (run x d))) := by
  refine (expose _ _).eqTrans (skip (i := 0) (j := 11) (by decide) _ (skip (i := 1) (j := 11) (by decide) _ (skip (i := 2) (j := 11) (by decide) _ (skip (i := 3) (j := 11) (by decide) _ (skip (i := 4) (j := 11) (by decide) _ (skip (i := 5) (j := 11) (by decide) _ (skip (i := 6) (j := 11) (by decide) _ (skip (i := 7) (j := 11) (by decide) _ (skip (i := 8) (j := 11) (by decide) _ (skip (i := 9) (j := 11) (by decide) _ (skip (i := 10) (j := 11) (by decide) _ (?_))))))))))))
  exact wrap 11 (Elevate.tail _ _ _)
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer