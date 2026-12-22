import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentObject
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

namespace Object
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Aux Aux.Replay
open Translation (split)
open Opening (R C Rmap Cmap)
open Elevate (Miss run)
open NumberLift (fixed body parts head rewrite canonical renameCtx pairCtx unpairCtx)
variable {m g : Term n}
def formRules : Rules 12 where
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
    match j with
    | 0 => exact .impIntro (rewrite (Elevate.run0 _ _ _) (Elevate.read0 _ _))
    | 1 => exact .impIntro (rewrite (Elevate.run1 _ _ _) (Elevate.read1 _ _))
    | 2 => exact .impIntro (rewrite (Elevate.run2 _ _ _) (Elevate.read2 _ _))
    | 3 => exact .impIntro (rewrite (Elevate.run3 _ _) (Elevate.read3 _))
    | 4 => exact .impIntro (rewrite (Elevate.run4 _ _) (Elevate.read4 _))
    | 5 =>
      let A := fixed (joinCode 5 x y)
      have e := parts ((Elevate.read5 x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      exact .impIntro (rewrite (Elevate.run5 _ _ _) (NumberLift.row _ e.conjLeft))
    | 6 => exact .impIntro (rewrite (Elevate.run6 _ _ _) assumeEq)
    | 7 => exact .impIntro (rewrite (Elevate.run7 _ _ _) assumeEq)
    | 9 =>
      let A := fixed (joinCode 9 x y)
      have e := parts ((Opening.both x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have l := read (spec.usePrior h (WidthScan.less d (Translation.lhsLt (.numeral 9) x y)))
      have r := read (spec.usePrior h (WidthScan.less d (Translation.rhsLt (.numeral 9) x y)))
      exact .impIntro (rewrite (Elevate.run9 _ _ _) (NumberLift.both ((PRA.under A l).impElim e.conjLeft)
        ((PRA.under A r).impElim e.conjRight)))
    | 8 =>
      let A := fixed (joinCode 8 x y)
      have e := NumberLift.body ((Opening.unary 8 (Consistency.form8 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read (spec.usePrior h (WidthScan.less d (rightBound (.numeral 8) (pair x y))))
      exact .impIntro (rewrite (Elevate.run8 _ _) (NumberLift.neg ((PRA.under A u).impElim e)))
    | 10 =>
      let A := fixed (joinCode 10 x y)
      have e := NumberLift.body ((Opening.unary 10 (Consistency.form10 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read (spec.usePrior h (WidthScan.deeper d (rightBound (.numeral 10) (pair x y))))
      exact .impIntro (rewrite (Elevate.run10 _ _) (NumberLift.obj ((PRA.under A u).impElim e)))
    | 11 =>
      let A := fixed (joinCode 11 x y)
      have e := NumberLift.body ((Opening.unary 11 (Consistency.form11 (pair x y))).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
      have u := read (spec.usePrior h (WidthScan.less d (rightBound (.numeral 11) (pair x y))))
      exact .impIntro (rewrite (Elevate.run11 _ _) (NumberLift.bind ((PRA.under A u).impElim e)))
    | j+12 => exact False.elim (by omega)

def up (h : Proof Δ (fixed x)) : Proof Δ (fixed (.unary LiftNumber.obj x)) :=
  rewrite (ternaryComp RenameCode.rename _ _ _ (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _)) (constantAt 1 _)) ((global formRules .zero x).impElim h)
def preserve (g _ : Term n) := Formula.imp (canonical g) (canonical (AddressCode.liftO g))
theorem preserveSub (g w : Term n) :
    (preserve (.var 0) (.var 1)).subst (slots g w) = preserve g w := by
  simp only [preserve,NumberLift.canonical,C,Evaluation.raw,AddressCode.pack,AddressCode.liftO,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst]
  rfl
def liftCtx (g : Term n) : Proof Δ (preserve g .zero) := by
  refine AnswerCode.Route.Plan.inductionOn preserve (.imp (.eq _ _) (.eq _ _)) preserveSub ?_ ?_ g .zero
  · intro j Γ d
    have e := (TreeScan.imageEq (Δ := Γ) LiftNumber.obj .zero).symmEq.eqTrans (TreeScan.imageNil _)
    exact .impIntro (renameCtx (PRA.under _ e) Elevate.nil)
  · intro j Γ a b d ih
    have e := (TreeScan.imageEq (Δ := Γ) LiftNumber.obj (cons a b)).symmEq.eqTrans
      ((TreeScan.imageCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (TreeScan.imageEq _ _)))
    let H := canonical (cons a b)
    have p := unpairCtx (x := a) (y := b) (Δ := H :: Γ) assumeEq
    exact .impIntro (renameCtx (PRA.under H e)
      (pairCtx (up p.conjLeft) ((PRA.under H ih).impElim p.conjRight)))

end Object
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer