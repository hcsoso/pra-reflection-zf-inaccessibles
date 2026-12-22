import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenFormLift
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

def canonical (g : Term n) := Formula.eq (C g) g
def pairCtx (h : Proof Δ (fixed x)) (k : Proof Δ (canonical y)) :
    Proof Δ (canonical (cons x y)) :=
  (Opening.push x y).eqTrans (mapTwo .nodeCode h k)
def unpairCtx (h : Proof Δ (canonical (cons x y))) : Proof Δ (.conj (fixed x) (canonical y)) := by
  have e := (Opening.push x y).symmEq.eqTrans h
  exact .conjIntro (head e) ((Script.Scan.tailEq _ _).symmEq.eqTrans
    ((mapOne .rightCode (mapOne .pred e)).eqTrans (Script.Scan.tailEq _ _)))

def preserve (g _ : Term n) := Formula.imp (canonical g) (canonical (AddressCode.liftN g))
theorem preserveSub (g w : Term n) :
    (preserve (.var 0) (.var 1)).subst (slots g w) = preserve g w := by
  simp only [preserve,canonical,C,Evaluation.raw,AddressCode.pack,AddressCode.liftN,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def renameCtx (e : Proof Δ (.eq x y)) (h : Proof Δ (canonical y)) :
    Proof Δ (canonical x) := (Cmap e).eqTrans (h.eqTrans e.symmEq)
def liftCtx (g : Term n) : Proof Δ (preserve g .zero) := by
  refine AnswerCode.Route.Plan.inductionOn preserve (.imp (.eq _ _) (.eq _ _)) preserveSub ?_ ?_ g .zero
  · intro j Γ d
    have e := (TreeScan.imageEq (Δ := Γ) LiftNumber.number .zero).symmEq.eqTrans (TreeScan.imageNil _)
    exact .impIntro (renameCtx (PRA.under _ e) Elevate.nil)
  · intro j Γ a b d ih
    have e := (TreeScan.imageEq (Δ := Γ) LiftNumber.number (cons a b)).symmEq.eqTrans
      ((TreeScan.imageCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (TreeScan.imageEq _ _)))
    let H := canonical (cons a b)
    have p := unpairCtx (x := a) (y := b) (Δ := H :: Γ) assumeEq
    exact .impIntro (renameCtx (PRA.under H e)
      (pairCtx (up p.conjLeft) ((PRA.under H ih).impElim p.conjRight)))
def commute (h : Proof Δ (canonical x)) :
    Proof Δ (.eq (C (AddressCode.liftN x)) (imageOf LiftNumber.number (C x))) :=
  ((liftCtx x).impElim h).eqTrans ((TreeScan.imageEq LiftNumber.number x).symmEq.eqTrans
    (mapOne (imageP LiftNumber.number) h.symmEq))

open SeedDescent (Tests)
def alias (b : Bool) (x : Term n) := if b then term x else fixed (Consistency.SignedLaw.raw x)
def code (b : Bool) := Test.code (alias b (.var (n := 3) 2))
def tests : Tests := ⟨code true,Test.code (alias false (cons .zero (.var (n := 3) 2))),code false⟩
theorem testEq (b : Bool) (m d x : Term n) :
    (alias b (.var 2)).subst (Scan.inputs m d x) = alias b x := by
  cases b <;> simp only [alias,term,fixed,num,Consistency.num,R,Evaluation.raw,AddressCode.quoted,
    Consistency.SignedLaw.raw,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst,↓reduceIte,Bool.false_eq_true]
  all_goals rfl
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer