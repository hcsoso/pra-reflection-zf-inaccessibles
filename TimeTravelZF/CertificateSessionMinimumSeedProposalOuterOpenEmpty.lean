import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenCompare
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

def rawZero (d : Term n) :
    Proof Δ (.eq (run .zero d) (joinCode 0 (bump d .zero) (bump d .zero))) := by
  let σ := row .zero d
  have s := src (Δ := Δ) .zero d
  have e : Proof Δ (two (MP.lhs Indexed.X) .zero d .zero) := (unaryComp tailP _ σ s).eqTrans tailZero
  have z := (unaryComp headP _ σ s).eqTrans ((unaryComp .rightCode .pred _ predZero).eqTrans
    Inaccessible.Deduction.Target.rightZero)
  have a : Proof Δ (two Target.l .zero d .zero) := (unaryComp .leftCode _ σ z).eqTrans leftZero
  have b : Proof Δ (two Target.r .zero d .zero) :=
    (unaryComp .rightCode _ σ z).eqTrans Inaccessible.Deduction.Target.rightZero
  exact (expose _ _).eqTrans (hit 0 e _ (wrap 0 (joined (shiftEq a) (shiftEq b))))

def readZero : Proof Δ (.eq (R (.zero (n := n))) (joinCode 0 .zero .zero)) := by
  let σ := Assembly.env AddressCode.step (.zero (n := n)) .zero
  have s := sourceAt (Δ := Δ) AddressCode.step .zero .zero
  have e := (unaryComp tailP _ σ s).eqTrans tailZero
  have z := (unaryComp headP _ σ s).eqTrans ((unaryComp .rightCode .pred _ predZero).eqTrans
    Inaccessible.Deduction.Target.rightZero)
  have a : Proof Δ (.eq (.app Target.l σ) .zero) := (unaryComp .leftCode _ σ z).eqTrans leftZero
  have b : Proof Δ (.eq (.app Target.r σ) .zero) :=
    (unaryComp .rightCode _ σ z).eqTrans Inaccessible.Deduction.Target.rightZero
  have t : Proof Δ (.eq (.app (Symbol.flag (MP.lhs Indexed.X) (constNat 2 0)) σ) .one) :=
    gateIntro e (constantAt 0 σ) (.refl _) (constantAt 1 σ)
  refine readTag ((unfoldAt AddressCode.step _ _).eqTrans (takeSucc _ _ _ σ t ?_))
    (readPair (readLiteral .zero) (readLiteral .zero))
  exact SourceProgram.Checked.tagEq 0 (SourceProgram.Checked.pairEq
    (unaryComp SourceProgram.literal _ _ a) (unaryComp SourceProgram.literal _ _ b))

def atomZero (m d : Term n) : Proof Δ (law m d .zero) := by
  let Γ := Internal.lower (room m d) (R .zero) :: Internal.lower m d :: Δ
  have h : Proof Γ (Internal.lower m d) := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (atomic (rawZero d) readZero (read0 _ _)
    ((Rename.Target.atPair liftIndex 0 (by decide) .zero .zero _ _).eqTrans
      (joinMap 0 (shiftAct h .zero) (shiftAct h .zero)))))

def atom8 (h : Proof Δ (law m d x)) : Proof Δ (law m d (tagTerm 8 x)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (R (tagTerm 8 x))
  let Γ := K :: H :: Δ
  have a : Proof Γ H := .logical (.premise (.succ .zero))
  have e := Opening.unary 8 (Consistency.form8 (Δ := Γ) x)
  have f := replaceBound (.refl _) e (Proof.logical (.premise .zero) : Proof Γ K)
  have r := ((PRA.under K (PRA.under H h)).impElim a).impElim
    (withinPrev (extendBound f (bodySmaller _ _)))
  exact .impIntro (.impIntro (atomic (run8 x d) e (Opening.unary 8 (Consistency.form8 _))
    ((Rename.Target.atNeg _ _ _ _ f).eqTrans (tagMap 8 r.symmEq))))
def atom11 (h : Proof Δ (law m d x)) : Proof Δ (law m d (tagTerm 11 x)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (R (tagTerm 11 x))
  let Γ := K :: H :: Δ
  have a : Proof Γ H := .logical (.premise (.succ .zero))
  have e := Opening.unary 11 (Consistency.form11 (Δ := Γ) x)
  have f := replaceBound (.refl _) e (Proof.logical (.premise .zero) : Proof Γ K)
  have r := ((PRA.under K (PRA.under H h)).impElim a).impElim
    (withinPrev (extendBound f (bodySmaller _ _)))
  exact .impIntro (.impIntro (atomic (run11 x d) e (Opening.unary 11 (Consistency.form11 _))
    ((small _ _ _ _ f).eqTrans (tagMap 11 r.symmEq))))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer