import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentSwap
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

def oMap (o : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Elevate.run x o) (Elevate.run y o)) :=
  mapThree RenameCode.rename e (.refl _) (.refl _)
def nMap (d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (NumberLift.lifted x d) (NumberLift.lifted y d)) :=
  mapTwo (Indexed.scan NumberLift.action) e (.refl _)

def step0 (d o x y : Term n) : Proof Δ (law d o (joinCode 0 x y)) :=
  .impIntro ((oMap o (NumberLift.low 0 (by decide) _ d)).eqTrans ((Elevate.run0 _ _ o).eqTrans
    ((nMap d (Elevate.run0 _ _ o)).eqTrans (NumberLift.low 0 (by decide) _ d)).symmEq))

def step1 (d o x y : Term n) : Proof Δ (law d o (joinCode 1 x y)) :=
  .impIntro ((oMap o (NumberLift.low 1 (by decide) _ d)).eqTrans ((Elevate.run1 _ _ o).eqTrans
    ((nMap d (Elevate.run1 _ _ o)).eqTrans (NumberLift.low 1 (by decide) _ d)).symmEq))

def step2 (d o x y : Term n) : Proof Δ (law d o (joinCode 2 x y)) :=
  .impIntro ((oMap o (NumberLift.low 2 (by decide) _ d)).eqTrans ((Elevate.run2 _ _ o).eqTrans
    ((nMap d (Elevate.run2 _ _ o)).eqTrans (NumberLift.low 2 (by decide) _ d)).symmEq))

def step3 (d o x : Term n) : Proof Δ (law d o (tagTerm 3 x)) :=
  .impIntro ((oMap o (NumberLift.low 3 (by decide) _ d)).eqTrans ((Elevate.run3 _ o).eqTrans
    ((nMap d (Elevate.run3 _ o)).eqTrans (NumberLift.low 3 (by decide) _ d)).symmEq))

def step4 (d o x : Term n) : Proof Δ (law d o (tagTerm 4 x)) :=
  .impIntro ((oMap o (NumberLift.low 4 (by decide) _ d)).eqTrans ((Elevate.run4 _ o).eqTrans
    ((nMap d (Elevate.run4 _ o)).eqTrans (NumberLift.low 4 (by decide) _ d)).symmEq))

def step5 (d o x y : Term n) : Proof Δ (law d o (joinCode 5 x y)) :=
  .impIntro ((oMap o (NumberLift.lift5 _ _ d)).eqTrans ((Elevate.run5 _ _ o).eqTrans
    ((nMap d (Elevate.run5 _ _ o)).eqTrans (NumberLift.lift5 _ _ d)).symmEq))

def step6 (d o x y : Term n) : Proof Δ (law d o (joinCode 6 x y)) :=
  .impIntro ((oMap o (NumberLift.lift6 _ _ d)).eqTrans ((Elevate.run6 _ _ o).eqTrans
    ((nMap d (Elevate.run6 _ _ o)).eqTrans (NumberLift.lift6 _ _ d)).symmEq))

def step7 (d o x y : Term n) : Proof Δ (law d o (joinCode 7 x y)) :=
  .impIntro ((oMap o (NumberLift.lift7 _ _ d)).eqTrans ((Elevate.run7 _ _ o).eqTrans
    ((nMap d (Elevate.run7 _ _ o)).eqTrans (NumberLift.lift7 _ _ d)).symmEq))

def step9 (m d o x y : Term n) : Case m d o (joinCode 9 x y) := by
  intro Γ h
  apply write
  let A := fixed (joinCode 9 x y)
  have e := parts ((Opening.both x y).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
  have l := prior h (WidthScan.less d (WidthScan.less o (Translation.lhsLt (.numeral 9) x y)))
  have r := prior h (WidthScan.less d (WidthScan.less o (Translation.rhsLt (.numeral 9) x y)))
  exact .impIntro ((oMap o (NumberLift.lift9 _ _ d)).eqTrans ((Elevate.run9 _ _ o).eqTrans
    ((joinMap 9 ((PRA.under A l).impElim e.conjLeft) ((PRA.under A r).impElim e.conjRight)).eqTrans
      ((nMap d (Elevate.run9 _ _ o)).eqTrans (NumberLift.lift9 _ _ d)).symmEq)))

def step8 (m d o x : Term n) : Case m d o (tagTerm 8 x) := by
  intro Γ h
  apply write
  let A := fixed (tagTerm 8 x)
  have e := NumberLift.body ((Opening.unary 8 (Consistency.form8 x)).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
  have u := prior h (WidthScan.less d (WidthScan.less o (rightBound (.numeral 8) x)))
  exact .impIntro ((oMap o (NumberLift.lift8 _ d)).eqTrans ((Elevate.run8 _ o).eqTrans
    ((tagMap 8 ((PRA.under A u).impElim e)).eqTrans
      ((nMap d (Elevate.run8 _ o)).eqTrans (NumberLift.lift8 _ d)).symmEq)))

def step10 (m d o x : Term n) : Case m d o (tagTerm 10 x) := by
  intro Γ h
  apply write
  let A := fixed (tagTerm 10 x)
  have e := NumberLift.body ((Opening.unary 10 (Consistency.form10 x)).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
  have u := prior h (WidthScan.less d (WidthScan.deeper o (rightBound (.numeral 10) x)))
  exact .impIntro ((oMap o (NumberLift.lift10 _ d)).eqTrans ((Elevate.run10 _ o).eqTrans
    ((tagMap 10 ((PRA.under A u).impElim e)).eqTrans
      ((nMap d (Elevate.run10 _ o)).eqTrans (NumberLift.lift10 _ d)).symmEq)))

def step11 (m d o x : Term n) : Case m d o (tagTerm 11 x) := by
  intro Γ h
  apply write
  let A := fixed (tagTerm 11 x)
  have e := NumberLift.body ((Opening.unary 11 (Consistency.form11 x)).symmEq.eqTrans (assumeEq : Proof (A :: Γ) A))
  have u := prior h (WidthScan.deeper d (WidthScan.less o (rightBound (.numeral 11) x)))
  exact .impIntro ((oMap o (NumberLift.lift11 _ d)).eqTrans ((Elevate.run11 _ o).eqTrans
    ((tagMap 11 ((PRA.under A u).impElim e)).eqTrans
      ((nMap d (Elevate.run11 _ o)).eqTrans (NumberLift.lift11 _ d)).symmEq)))
end Swap
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer