import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenRegular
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

def readEmpty : Proof Δ (.eq (num (n := n) .zero) (tagTerm 0 .zero)) := by
  let σ := Assembly.env SourceProgram.termStep (.zero (n := n)) .zero
  have s := sourceAt (Δ := Δ) SourceProgram.termStep .zero .zero
  have e := (unaryComp tailP _ σ s).eqTrans tailZero
  have z := (unaryComp headP _ σ s).eqTrans ((unaryComp .rightCode .pred _ predZero).eqTrans
    Inaccessible.Deduction.Target.rightZero)
  have t : Proof Δ (.eq (.app (Symbol.flag (MP.lhs Indexed.X) (constNat 2 0)) σ) .one) :=
    gateIntro e (constantAt 0 σ) (.refl _) (constantAt 1 σ)
  exact extract ((unfoldAt SourceProgram.termStep _ _).eqTrans (takeSucc _ _ _ σ t
    (SourceProgram.Checked.tagEq 0 (unaryComp SourceProgram.literal _ _ z)))) (Elevate.readLiteral .zero)
def readOther (h : Miss Δ j 5) (x y : Term n) :
    Proof Δ (.eq (num (split j x y)) (joinCode 4 (num x) (num y))) := by
  let s := SourceProgram.termStep
  refine extract ((unfoldAt s _ _).eqTrans ?_) (Elevate.readPair (.refl _) (.refl _))
  refine Elevate.rejectForm 0 (h 0 (by decide)) _ ?_
  refine Elevate.rejectForm 1 (h 1 (by decide)) _ ?_
  refine Elevate.rejectForm 2 (h 2 (by decide)) _ ?_
  refine Elevate.rejectForm 3 (h 3 (by decide)) _ ?_
  exact SourceProgram.Checked.tagEq 4 (SourceProgram.Checked.pairEq
    (Translation.fromLeft s j x y .zero) (Translation.fromRight s j x y .zero))
def varLift (x d : Term n) : Proof Δ (term (.binary numP (tagTerm 0 x) d)) := by
  let σ := Assembly.env numStep (tagTerm 0 x) d
  let v := Term.app (ifLt Shift.raw W Shift.raw (succ.apply₁ Shift.raw)) σ
  have e : Proof Δ (.eq (.binary numP (tagTerm 0 x) d) (tagTerm 0 v)) :=
    (unfoldAt numStep _ _).eqTrans (branchHit _ 0
      (binaryComp .nodeCode _ _ σ (.equation (.zero σ)) (.refl _)))
  exact termRewrite e (variableAt _)
def oneLift (x d : Term n) : Proof Δ (.eq (.binary numP (tagTerm 1 x) d) (tagTerm 1 x)) :=
  (unfoldAt numStep _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _
    (branchHit _ 1 (sourceAt _ _ _)))
def succLift (x d : Term n) :
    Proof Δ (.eq (.binary numP (tagTerm 2 x) d) (tagTerm 2 (.binary numP x d))) :=
  (unfoldAt numStep _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (j := 2) (by decide) _ (branchHit _ 2
      (wrapAt 2 (Translation.fromTail _ _ _ _)))))

def lift3 (x y d : Term n) : Proof Δ (.eq (.binary numP (joinCode 3 x y) d)
    (joinCode 3 (.binary numP x d) (.binary numP y d))) := by
  refine (unfoldAt numStep _ _).eqTrans ?_
  refine branchSkip (i := 0) (j := 3) (by decide) _ ?_
  refine branchSkip (i := 1) (j := 3) (by decide) _ ?_
  refine branchSkip (i := 2) (j := 3) (by decide) _ ?_
  refine branchHit _ 3 ?_
  exact wrapAt 3 (binaryComp .pairCode _ _ _ (Translation.fromLeft _ _ _ _ _)
    (Translation.fromRight _ _ _ _ _))
def lift4 (x y d : Term n) : Proof Δ (.eq (.binary numP (joinCode 4 x y) d)
    (joinCode 4 (.binary numP x d) (.binary numP y d))) := by
  refine (unfoldAt numStep _ _).eqTrans ?_
  refine branchSkip (i := 0) (j := 4) (by decide) _ ?_
  refine branchSkip (i := 1) (j := 4) (by decide) _ ?_
  refine branchSkip (i := 2) (j := 4) (by decide) _ ?_
  refine branchSkip (i := 3) (j := 4) (by decide) _ ?_
  exact wrapAt 4 (binaryComp .pairCode _ _ _ (Translation.fromLeft _ _ _ _ _)
    (Translation.fromRight _ _ _ _ _))
def termRules : Rules true 5 where
  empty m d := by
    intro Γ _
    apply write
    exact .impIntro (.absurd (.impElim (.succNotZero _)
      ((Internal.nodeEq _ _).symmEq.eqTrans (readEmpty.symmEq.eqTrans assumeEq))))
  other d x y h := by
    exact .impIntro (.absurd (.impElim (PRA.under _ (h 4 (by decide)))
      (head ((Proof.logical (.premise .zero)).symmEq.eqTrans (PRA.under _ (readOther h x y))))))
  known m d x y j lt := by
    intro Γ h
    apply write
    match j with
    | 0 => exact .impIntro (varLift _ _)
    | 1 => exact .impIntro (termRewrite (oneLift _ _) assumeEq)
    | 2 =>
      let A := term (joinCode 2 x y)
      have e := body ((succAt (pair x y)).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read ((spec true).usePrior h (WidthScan.less d (rightBound (.numeral 2) (pair x y))))
      exact .impIntro (termRewrite (succLift _ _) (next ((PRA.under A u).impElim e)))
    | 3 =>
      let A := term (joinCode 3 x y)
      have e := parts ((plusAt x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read ((spec true).usePrior h (WidthScan.less d (lhsLt (.numeral 3) x y)))
      have r := read ((spec true).usePrior h (WidthScan.less d (rhsLt (.numeral 3) x y)))
      exact .impIntro (termRewrite (lift3 _ _ _) (plus ((PRA.under A l).impElim e.conjLeft)
        ((PRA.under A r).impElim e.conjRight)))
    | 4 =>
      let A := term (joinCode 4 x y)
      have e := parts ((timesAt x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read ((spec true).usePrior h (WidthScan.less d (lhsLt (.numeral 4) x y)))
      have r := read ((spec true).usePrior h (WidthScan.less d (rhsLt (.numeral 4) x y)))
      exact .impIntro (termRewrite (lift4 _ _ _) (times ((PRA.under A l).impElim e.conjLeft)
        ((PRA.under A r).impElim e.conjRight)))
    | j+5 => exact False.elim (by omega)
def termLift (d : Term n) (h : Proof Δ (term x)) : Proof Δ (term (.binary numP x d)) :=
  (global termRules d x).impElim h
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer