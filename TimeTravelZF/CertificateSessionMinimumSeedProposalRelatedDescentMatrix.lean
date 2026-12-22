import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBudgetRaw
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

def renderedAt (d x : Term n) :
    Proof Δ (.eq (.binary AuxCode.matrix d x) (TreeScan.rendered (Budget.raw d x))) :=
  unaryComp (Source.render ZF.Bisimulation.templates) _ (slots d x) (.refl _)

def renderMap (e : Proof Δ (.eq x y)) : Proof Δ (.eq (TreeScan.rendered x) (TreeScan.rendered y)) :=
  mapOne (Source.render ZF.Bisimulation.templates) e

def matrixNeg (e : Proof Δ (Uniform.admissible d x)) :
    Proof Δ (.eq (.binary AuxCode.matrix d (cons .one x)) (deny (.binary AuxCode.matrix d x))) :=
  (renderedAt _ _).eqTrans ((renderMap (Budget.negAt e)).eqTrans
    ((renderNeg _).eqTrans (mapTwo .nodeCode (.refl _) (renderedAt _ _).symmEq)))

def matrixJoin (l : Proof Δ (Uniform.admissible d x)) (r : Proof Δ (Uniform.admissible d y)) :
    Proof Δ (.eq (.binary AuxCode.matrix d (Translation.split (.numeral 2) x y))
      (targetJoin (.binary AuxCode.matrix d x) (.binary AuxCode.matrix d y))) :=
  (renderedAt _ _).eqTrans ((renderMap (Budget.bothAt l r)).eqTrans ((renderJoin _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (renderedAt _ _).symmEq (renderedAt _ _).symmEq))))

def member (x y : Term n) := TreeScan.rendered (joinCode 1 x y)
def matrixEx (e : Proof Δ (Uniform.admissible (.unary .succ d) x)) :
    Proof Δ (.eq (.binary AuxCode.matrix d (cons (.numeral 3) x))
      (tagTerm 10 (targetJoin (member .zero (.unary .succ d))
        (.binary AuxCode.matrix (.unary .succ d) x)))) :=
  (renderedAt _ _).eqTrans ((renderMap (Budget.existsAt e)).eqTrans ((renderExists _).eqTrans
    (mapTwo .nodeCode (.refl _) ((renderJoin _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) (renderedAt _ _).symmEq))))))

def viewMap (e : Proof Δ (.eq i j)) (r : Proof Δ (.eq d k)) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Descend.view i d x) (Descend.view j k y)) :=
  mapThree .ifZero e (mapTwo AuxCode.matrix r h) (mapTwo AuxCode.signed h (.refl _))

def viewFixed (i : Term n) (ok : Proof Δ (Uniform.admissible d x)) :
    Proof Δ (NumberLift.fixed (Descend.view i d x)) := by
  refine Orient.split (.eq i .zero) ?_ ?_
  · exact NumberLift.rewrite (Driver.chooseZero assumeEq _ _) (PRA.under _ (NumberLift.matrix ok))
  · exact NumberLift.rewrite (Driver.chooseLive (.logical (.premise .zero)) _ _)
      (PRA.under _ (NumberLift.Signed.signed ok))

def flip (i : Term n) := Traversal.choose i .one .zero
def flipTwice (i d x : Term n) :
    Proof Δ (.eq (Descend.view (flip (flip i)) d x) (Descend.view i d x)) := by
  refine Orient.split (.eq i .zero) ?_ ?_
  · let A := Formula.eq i .zero
    have e : Proof (A :: Δ) A := assumeEq
    have f := Driver.chooseZero e .one .zero
    have g := Driver.chooseLive (liveEq f.symmEq (.succNotZero _)) .one .zero
    exact (Driver.chooseZero g _ _).eqTrans (Driver.chooseZero e _ _).symmEq
  · let A := nonzeroTerm i
    have e : Proof (A :: Δ) A := .logical (.premise .zero)
    have f := Driver.chooseLive e .one .zero
    have g := Driver.chooseZero f .one .zero
    exact (Driver.chooseLive (liveEq g.symmEq (.succNotZero _)) _ _).eqTrans (Driver.chooseLive e _ _).symmEq
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer