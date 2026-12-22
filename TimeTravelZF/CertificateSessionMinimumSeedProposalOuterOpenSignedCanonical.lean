import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumContext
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

open Translation (fromTail fromLeft fromRight)
open Consistency.SignedLaw (raw)
namespace Signed
theorem atAtom (m d x : Term n) :
    (alias false (cons .zero (.var 2))).subst (Scan.inputs m d x) = alias false (cons .zero x) := by
  simp only [alias,fixed,R,Evaluation.raw,AddressCode.quoted,cons,
    Consistency.SignedLaw.raw,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst,↓reduceIte,Bool.false_eq_true]
  rfl
def put0 (h : Proof Δ (term x)) : Proof Δ (tests.terms.output m d x) := by
  have a := (Test.correct (Scan.inputs m d x) (show QuantifierFree (n := 3) (alias true (.var 2)) from .eq _ _))
  apply a.give
  rw [testEq true]
  exact h
def get0 (h : Proof Δ (tests.terms.output m d x)) : Proof Δ (term x) := by
  have a := (Test.correct (Scan.inputs m d x) (show QuantifierFree (n := 3) (alias true (.var 2)) from .eq _ _)).take h
  rw [testEq true] at a
  exact a
def put1 (h : Proof Δ (fixed (Consistency.SignedLaw.raw (cons .zero x)))) : Proof Δ (tests.atoms.output m d x) := by
  have a := (Test.correct (Scan.inputs m d x) (show QuantifierFree (n := 3) (alias false (cons .zero (.var 2))) from .eq _ _))
  apply a.give
  rw [atAtom]
  exact h
def get1 (h : Proof Δ (tests.atoms.output m d x)) : Proof Δ (fixed (Consistency.SignedLaw.raw (cons .zero x))) := by
  have a := (Test.correct (Scan.inputs m d x) (show QuantifierFree (n := 3) (alias false (cons .zero (.var 2))) from .eq _ _)).take h
  rw [atAtom] at a
  exact a
def put2 (h : Proof Δ (fixed (Consistency.SignedLaw.raw x))) : Proof Δ (tests.forms.output m d x) := by
  have a := (Test.correct (Scan.inputs m d x) (show QuantifierFree (n := 3) (alias false (.var 2)) from .eq _ _))
  apply a.give
  rw [testEq false]
  exact h
def get2 (h : Proof Δ (tests.forms.output m d x)) : Proof Δ (fixed (Consistency.SignedLaw.raw x)) := by
  have a := (Test.correct (Scan.inputs m d x) (show QuantifierFree (n := 3) (alias false (.var 2)) from .eq _ _)).take h
  rw [testEq false] at a
  exact a
def same (l : Proof Δ (term x)) (r : Proof Δ (term y)) : Proof Δ (fixed (Consistency.SignedLaw.raw (cons .zero (split .zero x y)))) := by
  let s := AuxCode.step
  let a := split .zero x y
  have e := MP.right (sourceAt s (cons .zero a) .zero (Δ := Δ))
  have h : Proof Δ (.eq (Consistency.SignedLaw.raw (cons .zero a)) (cons (.numeral 6) (pair x y))) := by
    refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
    exact takeZero _ _ _ _ (MP.left e) (wrapAt 6 (MP.right e))
  exact rewrite h (NumberLift.same l r)
def less (l : Proof Δ (term x)) (r : Proof Δ (term y)) : Proof Δ (fixed (Consistency.SignedLaw.raw (cons .zero (split .one x y)))) := by
  let s := AuxCode.step
  let a := split .one x y
  have e := MP.right (sourceAt s (cons .zero a) .zero (Δ := Δ))
  have h : Proof Δ (.eq (Consistency.SignedLaw.raw (cons .zero a)) (cons (.numeral 7) (pair x y))) := by
    refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
    exact takeSucc _ _ _ _ (MP.left e) (wrapAt 7 (MP.right e))
  exact rewrite h (NumberLift.less l r)

def neg (h : Proof Δ (fixed (Consistency.SignedLaw.raw x))) : Proof Δ (fixed (Consistency.SignedLaw.raw (cons .one x))) := by
  let s := AuxCode.step
  have e : Proof Δ (.eq (Consistency.SignedLaw.raw (cons .one x)) (cons (.numeral 8) (Consistency.SignedLaw.raw x))) := by
    refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
    exact wrapAt 8 (fromTail s .one x .zero)
  exact rewrite e (NumberLift.neg h)

def ex (h : Proof Δ (fixed (Consistency.SignedLaw.raw x))) : Proof Δ (fixed (Consistency.SignedLaw.raw (cons (.numeral 3) x))) := by
  let s := AuxCode.step
  have e : Proof Δ (.eq (Consistency.SignedLaw.raw (cons (.numeral 3) x)) (cons (.numeral 11) (Consistency.SignedLaw.raw x))) := by
    refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
      (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
    exact wrapAt 11 (fromTail s (.numeral 3) x .zero)
  exact rewrite e (NumberLift.bind h)

def both (h : Proof Δ (fixed (Consistency.SignedLaw.raw x))) (k : Proof Δ (fixed (Consistency.SignedLaw.raw y))) :
    Proof Δ (fixed (Consistency.SignedLaw.raw (split (.numeral 2) x y))) := by
  let s := AuxCode.step
  have e : Proof Δ (.eq (Consistency.SignedLaw.raw (split (.numeral 2) x y)) (cons (.numeral 9) (pair (Consistency.SignedLaw.raw x) (Consistency.SignedLaw.raw y)))) := by
    refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
      (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
    exact wrapAt 9 (binaryComp .pairCode _ _ _ (fromLeft s (.numeral 2) x y .zero)
      (fromRight s (.numeral 2) x y .zero))
  exact rewrite e (NumberLift.both h k)

def rules : tests.Laws where
  variableAt _ := put0 (variableAt _)
  literal h := put0 ((zeroAt _).eqTrans (tagMap 1 h.symmEq))
  successor _ h := put0 (next (get0 h))
  plus _ _ h k := put0 (plus (get0 h) (get0 k))
  times _ _ h k := put0 (times (get0 h) (get0 k))
  same _ _ h k := put1 (same (get0 h) (get0 k))
  less _ _ h k := put1 (less (get0 h) (get0 k))
  atomic _ h := put2 (get1 h)
  negative _ h := put2 (neg (get2 h))
  both _ _ h k := put2 (both (get2 h) (get2 k))
  binder _ h := put2 (ex (get2 h))
def signed (h : Proof Δ (Uniform.admissible m x)) : Proof Δ (fixed (Consistency.SignedLaw.raw x)) :=
  get2 (rules.accepted .zero h)
end Signed
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer