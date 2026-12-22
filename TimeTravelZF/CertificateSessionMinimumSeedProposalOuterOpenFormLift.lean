import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenTermLift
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

namespace NumberLift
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

set_option maxHeartbeats 140000

open Elevate (num joinMap tagMap Miss)
open SourceProgram.Checked (taggedAt pairedAt)
open LiftNumber (numStep numP stepFor)
open Translation (split)

attribute [local irreducible] Arithmetic.Certificate.program

def action := stepFor numP
def lifted (x d : Term n) := Term.binary (Indexed.scan action) x d
def low (j : Nat) (lt : j < 5) (x d : Term n) :
    Proof Δ (.eq (lifted (tagTerm j x) d) (tagTerm j x)) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine Elevate.rejectForm 5 (Travel.Anchor.distinct j 5 (by omega)) _ ?_
  refine Elevate.rejectForm 6 (Travel.Anchor.distinct j 6 (by omega)) _ ?_
  refine Elevate.rejectForm 7 (Travel.Anchor.distinct j 7 (by omega)) _ ?_
  refine Elevate.rejectForm 8 (Travel.Anchor.distinct j 8 (by omega)) _ ?_
  refine Elevate.rejectForm 9 (Travel.Anchor.distinct j 9 (by omega)) _ ?_
  refine Elevate.rejectForm 10 (Travel.Anchor.distinct j 10 (by omega)) _ ?_
  refine Elevate.rejectForm 11 (Travel.Anchor.distinct j 11 (by omega)) _ ?_
  exact sourceAt _ _ _
def lift5 (x y d : Term n) :
    Proof Δ (.eq (lifted (joinCode 5 x y) d) (joinCode 5 (.binary numP x d) y)) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchHit _ 5 ?_
  exact wrapAt 5 (binaryComp .pairCode _ _ _
    (binaryComp numP _ _ _ (Translation.leftAt _ _ _ _ _) (depthAt _ _ _))
    (Translation.rightAt _ _ _ _ _))
def lift6 (x y d : Term n) :
    Proof Δ (.eq (lifted (joinCode 6 x y) d) (joinCode 6 (.binary numP x d) (.binary numP y d))) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchSkip (i := 5) (j := 6) (by decide) _ ?_
  refine branchHit _ 6 ?_
  exact wrapAt 6 (binaryComp .pairCode _ _ _
    (binaryComp numP _ _ _ (Translation.leftAt _ _ _ _ _) (depthAt _ _ _))
    (binaryComp numP _ _ _ (Translation.rightAt _ _ _ _ _) (depthAt _ _ _)))
def lift7 (x y d : Term n) :
    Proof Δ (.eq (lifted (joinCode 7 x y) d) (joinCode 7 (.binary numP x d) (.binary numP y d))) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchSkip (i := 5) (j := 7) (by decide) _ ?_
  refine branchSkip (i := 6) (j := 7) (by decide) _ ?_
  refine branchHit _ 7 ?_
  exact wrapAt 7 (binaryComp .pairCode _ _ _
    (binaryComp numP _ _ _ (Translation.leftAt _ _ _ _ _) (depthAt _ _ _))
    (binaryComp numP _ _ _ (Translation.rightAt _ _ _ _ _) (depthAt _ _ _)))
def lift8 (x d : Term n) :
    Proof Δ (.eq (lifted (tagTerm 8 x) d) (tagTerm 8 (lifted x d))) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchSkip (i := 5) (j := 8) (by decide) _ ?_
  refine branchSkip (i := 6) (j := 8) (by decide) _ ?_
  refine branchSkip (i := 7) (j := 8) (by decide) _ ?_
  refine branchHit _ 8 ?_
  exact wrapAt 8 (Translation.fromTail _ _ _ _)
def lift9 (x y d : Term n) :
    Proof Δ (.eq (lifted (joinCode 9 x y) d) (joinCode 9 (lifted x d) (lifted y d))) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchSkip (i := 5) (j := 9) (by decide) _ ?_
  refine branchSkip (i := 6) (j := 9) (by decide) _ ?_
  refine branchSkip (i := 7) (j := 9) (by decide) _ ?_
  refine branchSkip (i := 8) (j := 9) (by decide) _ ?_
  refine branchHit _ 9 ?_
  exact wrapAt 9 (binaryComp .pairCode _ _ _
    (Translation.fromLeft _ _ _ _ _) (Translation.fromRight _ _ _ _ _))
def lift10 (x d : Term n) :
    Proof Δ (.eq (lifted (tagTerm 10 x) d) (tagTerm 10 (lifted x d))) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchSkip (i := 5) (j := 10) (by decide) _ ?_
  refine branchSkip (i := 6) (j := 10) (by decide) _ ?_
  refine branchSkip (i := 7) (j := 10) (by decide) _ ?_
  refine branchSkip (i := 8) (j := 10) (by decide) _ ?_
  refine branchSkip (i := 9) (j := 10) (by decide) _ ?_
  refine branchHit _ 10 ?_
  exact wrapAt 10 (Translation.fromTail _ _ _ _)
def lift11 (x d : Term n) :
    Proof Δ (.eq (lifted (tagTerm 11 x) d) (tagTerm 11 (lifted x (.unary .succ d)))) := by
  refine (unfoldAt action _ _).eqTrans ?_
  refine branchSkip (i := 5) (j := 11) (by decide) _ ?_
  refine branchSkip (i := 6) (j := 11) (by decide) _ ?_
  refine branchSkip (i := 7) (j := 11) (by decide) _ ?_
  refine branchSkip (i := 8) (j := 11) (by decide) _ ?_
  refine branchSkip (i := 9) (j := 11) (by decide) _ ?_
  refine branchSkip (i := 10) (j := 11) (by decide) _ ?_
  refine branchHit _ 11 ?_
  exact wrapAt 11 (Translation.fromDeeper _ _ _ _)

def formRules : Rules false 12 where
  empty m d := by
    intro Γ _
    apply write
    exact .impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (Elevate.readZero.symmEq.eqTrans assumeEq))))
  other d x y h := by
    have e := Elevate.unknownRead (j := _) (Δ := _) (fun i lt => h i (by omega)) (pair x y)
    exact .impIntro (.absurd (.impElim (PRA.under _ (h 11 (by decide)))
      (head ((Proof.logical (.premise .zero)).symmEq.eqTrans (PRA.under _ e)))))
  known m d x y j lt := by
    intro Γ h
    apply write
    by_cases l : j < 5
    · exact .impIntro (rewrite (low j l _ _) assumeEq)
    match j with
    | 0 => exact False.elim (by omega)
    | 1 => exact False.elim (by omega)
    | 2 => exact False.elim (by omega)
    | 3 => exact False.elim (by omega)
    | 4 => exact False.elim (by omega)
    | 5 =>
      let A := fixed (joinCode 5 x y)
      have e := parts ((Elevate.read5 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro (rewrite (lift5 _ _ _) (row _ (termLift d e.conjLeft)))
    | 6 =>
      let A := fixed (joinCode 6 x y)
      have e := parts ((Elevate.read6 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro (rewrite (lift6 _ _ _) (same (termLift d e.conjLeft) (termLift d e.conjRight)))
    | 7 =>
      let A := fixed (joinCode 7 x y)
      have e := parts ((Elevate.read7 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro (rewrite (lift7 _ _ _) (less (termLift d e.conjLeft) (termLift d e.conjRight)))
    | 9 =>
      let A := fixed (joinCode 9 x y)
      have e := parts ((Opening.both x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read ((spec false).usePrior h (WidthScan.less d (lhsLt (.numeral 9) x y)))
      have r := read ((spec false).usePrior h (WidthScan.less d (rhsLt (.numeral 9) x y)))
      exact .impIntro (rewrite (lift9 _ _ _) (both ((PRA.under A l).impElim e.conjLeft)
        ((PRA.under A r).impElim e.conjRight)))
    | 8 =>
      let A := fixed (joinCode 8 x y)
      have e := body ((Opening.unary 8 (Consistency.form8 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec false).usePrior h (WidthScan.less d (rightBound (.numeral 8) (pair x y))))
      exact .impIntro (rewrite (lift8 _ _) (neg ((PRA.under A u).impElim e)))
    | 10 =>
      let A := fixed (joinCode 10 x y)
      have e := body ((Opening.unary 10 (Consistency.form10 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec false).usePrior h (WidthScan.less d (rightBound (.numeral 10) (pair x y))))
      exact .impIntro (rewrite (lift10 _ _) (obj ((PRA.under A u).impElim e)))
    | 11 =>
      let A := fixed (joinCode 11 x y)
      have e := body ((Opening.unary 11 (Consistency.form11 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec false).usePrior h (WidthScan.deeper d (rightBound (.numeral 11) (pair x y))))
      exact .impIntro (rewrite (lift11 _ _) (bind ((PRA.under A u).impElim e)))
    | j+12 => exact False.elim (by omega)

def formLift (d : Term n) (h : Proof Δ (fixed x)) : Proof Δ (fixed (lifted x d)) :=
  (global formRules d x).impElim h
def up (h : Proof Δ (fixed x)) : Proof Δ (fixed (.unary LiftNumber.number x)) :=
  rewrite (binaryComp (Indexed.scan action) (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))) (formLift .zero h)
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer