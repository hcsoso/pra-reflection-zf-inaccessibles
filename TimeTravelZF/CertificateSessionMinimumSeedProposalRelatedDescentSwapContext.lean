import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentSwapApply
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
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


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

namespace Swap
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Aux Aux.Replay
open Translation (split)
open Opening (R C Rmap Cmap)
open Elevate (Miss run joinMap tagMap)
open NumberLift (fixed body parts head rewrite canonical renameCtx pairCtx unpairCtx)
variable {m g : Term n}

variable {o : Term n}

open AddressCode (liftN liftO)
def objNil : Proof Δ (.eq (liftO .zero) .zero) :=
  (TreeScan.imageEq LiftNumber.obj _).symmEq.eqTrans (TreeScan.imageNil _)
def objCons (a b : Term n) :
    Proof Δ (.eq (liftO (cons a b)) (cons (.unary LiftNumber.obj a) (liftO b))) :=
  (TreeScan.imageEq LiftNumber.obj _).symmEq.eqTrans
    ((TreeScan.imageCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (TreeScan.imageEq _ _)))
def numberNil : Proof Δ (.eq (liftN .zero) .zero) :=
  (TreeScan.imageEq LiftNumber.number _).symmEq.eqTrans (TreeScan.imageNil _)
def numberCons (a b : Term n) :
    Proof Δ (.eq (liftN (cons a b)) (cons (.unary LiftNumber.number a) (liftN b))) :=
  (TreeScan.imageEq LiftNumber.number _).symmEq.eqTrans
    ((TreeScan.imageCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (TreeScan.imageEq _ _)))
def preserve (g _ : Term n) := Formula.imp (canonical g) (.eq (liftO (liftN g)) (liftN (liftO g)))
theorem preserveSub (g w : Term n) :
    (preserve (.var 0) (.var 1)).subst (slots g w) = preserve g w := by
  simp only [preserve,NumberLift.canonical,C,Evaluation.raw,AddressCode.pack,liftO,liftN,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst]
  rfl
def liftCtx (g : Term n) : Proof Δ (preserve g .zero) := by
  refine AnswerCode.Route.Plan.inductionOn preserve (.imp (.eq _ _) (.eq _ _)) preserveSub ?_ ?_ g .zero

  · intro j Γ d
    exact .impIntro ((mapTwo _ numberNil (.refl .zero)).eqTrans
      (objNil.eqTrans ((mapTwo _ objNil (.refl .zero)).eqTrans numberNil).symmEq))
  · intro j Γ a b d ih
    let H := canonical (cons a b)
    have p := unpairCtx (x := a) (y := b) (Δ := H :: Γ) assumeEq
    exact .impIntro (((mapTwo _ (numberCons a b) (.refl .zero)).eqTrans (objCons _ _)).eqTrans
      ((mapTwo .nodeCode (commute p.conjLeft) ((PRA.under H ih).impElim p.conjRight)).eqTrans
      ((mapTwo _ (objCons a b) (.refl .zero)).eqTrans (numberCons _ _)).symmEq))
end Swap
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer