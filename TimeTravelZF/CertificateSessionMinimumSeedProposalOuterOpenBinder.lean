import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenEmpty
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

def atom9 (h : Proof Δ (law m d x)) (k : Proof Δ (law m d y)) :
    Proof Δ (law m d (targetJoin x y)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (R (targetJoin x y))
  let Γ := K :: H :: Δ
  have a : Proof Γ H := .logical (.premise (.succ .zero))
  have e := Opening.both (Δ := Γ) x y
  have f := replaceBound (.refl _) e (Proof.logical (.premise .zero) : Proof Γ K)
  have l := ((PRA.under K (PRA.under H h)).impElim a).impElim
    (withinPrev (extendBound f (leftSmaller _ _ _)))
  have r := ((PRA.under K (PRA.under H k)).impElim a).impElim
    (withinPrev (extendBound f (rightSmaller _ _ _)))
  exact .impIntro (.impIntro (atomic (run9 x y d) e (Opening.both _ _)
    ((Rename.Target.atJoin _ _ _ _ _ f).eqTrans (joinMap 9 l.symmEq r.symmEq))))

def enough (h : Proof Δ (Internal.lower m d))
    (fit : Proof Δ (Internal.lower (room m d) (.unary .succ a))) :
    Proof Δ (Internal.lower m (.unary .succ d)) := by
  let b := Term.binary .sub (room m d) (.unary .succ a)
  have e := (succAdd d (.binary .add a b)).eqTrans ((addSucc d _).symmEq.eqTrans
    ((mapTwo .add (.refl d) ((succAdd a b).symmEq.eqTrans fit)).eqTrans h))
  exact fitOfGap e

def atom10 (h : Proof Δ (law m (.unary .succ d) x)) : Proof Δ (law m d (tagTerm 10 x)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (R (tagTerm 10 x))
  let Γ := K :: H :: Δ
  have a : Proof Γ H := .logical (.premise (.succ .zero))
  have e := Opening.unary 10 (Consistency.form10 (Δ := Γ) x)
  have f := replaceBound (.refl _) e (Proof.logical (.premise .zero) : Proof Γ K)
  have fit := extendBound f (bodySmaller _ _)
  have eq := Internal.subSucc (Δ := Γ) m d
  have r := ((PRA.under K (PRA.under H h)).impElim (enough a fit)).impElim
    (replaceBound eq.symmEq (.refl _) (prevAllowance fit))
  have child := mapTwo (paramCourse (Rename.Target.step liftIndex))
    (mapTwo .pairCode (.refl (R x)) eq.symmEq) (.refl (param m))
  exact .impIntro (.impIntro (atomic (run10 x d) e (Opening.unary 10 (Consistency.form10 _))
    ((Rename.Target.atExists _ _ _ _ f).eqTrans (tagMap 10 (child.eqTrans r.symmEq)))))

def spec : Spec := ⟨Test.code (law (.var 0) (.var 1) (.var 2))⟩
theorem plain : QuantifierFree (law (.var (n := 3) 0) (.var 1) (.var 2)) :=
  .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))
theorem lawSub (m d x : Term n) :
    (law (.var 0) (.var 1) (.var 2)).subst (Scan.inputs m d x) = law m d x := by
  simp only [law,agree,Internal.lower,mapped,room,param,R,Evaluation.raw,AddressCode.quoted,
    Rename.Target.entry,Rename.key,Travel.pair,run,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  rfl
def write (h : Proof Δ (law m d x)) : Proof Δ (spec.claim m d x) := by
  rw [← lawSub] at h
  exact (Test.correct (Scan.inputs m d x) plain).give h
def read (h : Proof Δ (spec.claim m d x)) : Proof Δ (law m d x) := by
  rw [← lawSub]
  exact (Test.correct (Scan.inputs m d x) plain).take h
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer