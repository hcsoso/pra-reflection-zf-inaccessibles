import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenBinder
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

def Miss (Δ : List (Formula n)) (j : Term n) (k : Nat) :=
  ∀ i : Nat, i < k → Proof Δ (Formula.eq j (.numeral i)).neg
def miss {σ : Fin 2 → Term n} (h : Proof Δ (.eq (.app p σ) x))
    (k : Proof Δ (.eq (.app q σ) y)) (e : Proof Δ (Formula.eq x y).neg) :
    Proof Δ (.eq (.app (Symbol.flag p q) σ) .zero) := by
  have eq := gateEquation p q (constNat 2 1) σ h k
  let a := Term.binary .sub x y
  let b := Term.binary .sub y x
  refine eq.eqTrans (casesOf (zeroCases a) ?_ ?_)
  · let A := Formula.eq a .zero
    have u : Proof (A :: Δ) A := assumeEq
    refine (mapThree .ifZero u (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans ?_)
    refine casesOf (zeroCases b) ?_ ?_
    · exact .absurd (.impElim (PRA.under _ (PRA.under _ e))
        (bothSubZero (PRA.under _ u) assumeEq))
    · exact (mapThree .ifZero (y := .unary .succ (.unary .pred b)) assumeEq (.refl _) (.refl _)).eqTrans
        (succBranch _ _ _)
  · exact (mapThree .ifZero (y := .unary .succ (.unary .pred a)) assumeEq (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _)

def reject (i : Nat) (e : Proof Δ (Formula.eq j (.numeral i)).neg) (g : Program 3)
    (h : Proof Δ (three f (cons j x) d a)) :
    Proof Δ (three (RenameCode.branch i g f) (cons j x) d a) :=
  takeZero _ f g (env (cons j x) d) (liftEq (p := Symbol.flag (MP.lhs Indexed.X) (constNat 2 i))
    (miss (MP.left (src _ _)) (constantAt i _) e)) h
def rejectForm (i : Nat) (e : Proof Δ (Formula.eq j (.numeral i)).neg) (g : Program 2)
    (h : Proof Δ (gets s p (cons j x) d a)) : Proof Δ (gets s (Symbol.branch i g p) (cons j x) d a) :=
  takeZero _ p g (Assembly.env s (cons j x) d)
    (miss (MP.left (sourceAt _ _ _)) (constantAt i _) e) h
def unknown (h : Miss Δ j 11) (x d : Term n) :
    Proof Δ (.eq (run (cons j x) d) (tagTerm 11 (run x d))) := by
  refine (expose _ _).eqTrans ?_
  refine reject 0 (h 0 (by decide)) _ ?_
  refine reject 1 (h 1 (by decide)) _ ?_
  refine reject 2 (h 2 (by decide)) _ ?_
  refine reject 3 (h 3 (by decide)) _ ?_
  refine reject 4 (h 4 (by decide)) _ ?_
  refine reject 5 (h 5 (by decide)) _ ?_
  refine reject 6 (h 6 (by decide)) _ ?_
  refine reject 7 (h 7 (by decide)) _ ?_
  refine reject 8 (h 8 (by decide)) _ ?_
  refine reject 9 (h 9 (by decide)) _ ?_
  refine reject 10 (h 10 (by decide)) _ ?_
  exact wrap 11 (Elevate.tail _ _ _)
def unknownRead (h : Miss Δ j 11) (x : Term n) :
    Proof Δ (.eq (R (cons j x)) (tagTerm 11 (R x))) := by
  have q : Proof Δ (.eq (Consistency.form (cons j x))
      (SourceProgram.Checked.taggedAt 11 (Consistency.form x))) := by
    refine (unfoldAt AddressCode.step _ _).eqTrans ?_
    refine rejectForm 0 (h 0 (by decide)) _ ?_
    refine rejectForm 1 (h 1 (by decide)) _ ?_
    refine rejectForm 2 (h 2 (by decide)) _ ?_
    refine rejectForm 3 (h 3 (by decide)) _ ?_
    refine rejectForm 4 (h 4 (by decide)) _ ?_
    refine rejectForm 5 (h 5 (by decide)) _ ?_
    refine rejectForm 6 (h 6 (by decide)) _ ?_
    refine rejectForm 7 (h 7 (by decide)) _ ?_
    refine rejectForm 8 (h 8 (by decide)) _ ?_
    refine rejectForm 9 (h 9 (by decide)) _ ?_
    refine rejectForm 10 (h 10 (by decide)) _ ?_
    exact SourceProgram.Checked.tagEq 11 (Translation.fromTail AddressCode.step j x .zero)
  exact readTag q (ContextRead.move (Consistency.expand _).symmEq)
def large (k : Miss Δ j 11) (h : Proof Δ (law m d x)) : Proof Δ (law m d (cons j x)) := by
  let H := Internal.lower m d
  let K := Internal.lower (room m d) (R (cons j x))
  let Γ := K :: H :: Δ
  have a : Proof Γ H := .logical (.premise (.succ .zero))
  have e := PRA.under K (PRA.under H (unknownRead k x))
  have f := replaceBound (.refl _) e (Proof.logical (.premise .zero) : Proof Γ K)
  have r := ((PRA.under K (PRA.under H h)).impElim a).impElim
    (withinPrev (extendBound f (bodySmaller _ _)))
  exact .impIntro (.impIntro (atomic (PRA.under K (PRA.under H (unknown k x d))) e
    (Opening.unary 11 (Consistency.form11 _)) ((small _ _ _ _ f).eqTrans (tagMap 11 r.symmEq))))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer