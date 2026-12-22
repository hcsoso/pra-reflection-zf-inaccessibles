import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenLifting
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

open Rename (act)
open Rename.Target (entry)

def commutes (g _ : Term n) :=
  Formula.eq (C (AddressCode.liftO g)) (imageOf Commute.targetLift (C g))
theorem commuteSub (g w : Term n) :
    (commutes (.var 0) (.var 1)).subst (slots g w) = commutes g w := by
  simp only [commutes,C,Evaluation.raw,AddressCode.pack,AddressCode.liftO,imageOf,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def nil : Proof Δ (.eq (C (Term.zero (n := n))) .zero) := by
  let c := constNat 1 (program (Source.Quote.lit 0))
  have e : Proof Δ (.eq (AddressCode.pack .zero) AddressCode.nil) :=
    (foldNil c AddressCode.packStep .zero).eqTrans (constantAt _ _)
  exact (ContextRead.move e).eqTrans Verify.base
def contexts (g : Term n) :
    Proof Δ (.eq (C (AddressCode.liftO g)) (imageOf Commute.targetLift (C g))) := by
  refine AnswerCode.Route.Plan.inductionOn commutes (.eq _ _) commuteSub ?_ ?_ g .zero
  · intro j Γ d
    have e := (TreeScan.imageEq (Δ := Γ) LiftNumber.obj .zero).symmEq.eqTrans (TreeScan.imageNil _)
    exact (Cmap e).eqTrans (nil.eqTrans
      ((mapOne (imageP Commute.targetLift) nil).eqTrans (TreeScan.imageNil _)).symmEq)
  · intro j Γ a b d ih
    have e := (TreeScan.imageEq (Δ := Γ) LiftNumber.obj (cons a b)).symmEq.eqTrans
      ((TreeScan.imageCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (TreeScan.imageEq _ _)))
    have v := (mapOne (imageP Commute.targetLift) (Opening.push (Δ := Γ) a b)).eqTrans
      (TreeScan.imageCons _ _ _)
    exact (Cmap e).eqTrans ((Opening.push _ _).eqTrans
      ((mapTwo .nodeCode (closed a) ih).eqTrans v.symmEq))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer