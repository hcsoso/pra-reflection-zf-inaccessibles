import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenRenameCells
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

open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Consistency (form form0 form1 form5 form6 form7)
def form2 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 2) (pair x y))) (taggedAt 2 (pairedAt (.unary literal x) (.unary literal y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _ (branchSkip (i := 1) (j := 2) (by decide) _ (branchHit _ 2 ?_)))
  exact tagEq 2 (pairEq (unaryComp literal _ _ (Translation.leftAt s (.numeral 2) x y .zero)) (unaryComp literal _ _ (Translation.rightAt s (.numeral 2) x y .zero)))
def form3 (x : Term n) :
    Proof Δ (.eq (form (tagTerm 3 x)) (taggedAt 3 (.unary literal x))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (j := 3) (by decide) _ (branchSkip (i := 2) (j := 3) (by decide) _ (branchHit _ 3 ?_))))
  exact tagEq 3 (unaryComp literal _ _ (MP.right (sourceAt _ _ _)))
def form4 (x : Term n) :
    Proof Δ (.eq (form (tagTerm 4 x)) (taggedAt 4 (.unary literal x))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _ (branchSkip (i := 1) (j := 4) (by decide) _ (branchSkip (i := 2) (j := 4) (by decide) _ (branchSkip (i := 3) (j := 4) (by decide) _ (branchHit _ 4 ?_)))))
  exact tagEq 4 (unaryComp literal _ _ (MP.right (sourceAt _ _ _)))
def readLiteral (x : Term n) : Proof Δ (.eq (Evaluation.raw (.unary literal x)) x) := by
  let A := Formula.eq (Evaluation.raw (.unary literal (.var (n := n+1) 0))) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Evaluation.raw,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,Term.subst_unary,Term.subst,Fin.cases_zero]
      exact (ContextRead.move (iterBase (program (.zero 2)) Fuel.step)).eqTrans Verify.base
    · simp only [A,Evaluation.raw,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,Term.subst_unary,Term.subst,Fin.cases_zero]
      exact .impIntro ((ContextRead.move (SourceProgram.Checked.next _)).eqTrans
        ((Verify.successor _).eqTrans (mapOne .succ (.logical (.premise .zero)))))
  simpa only [A,Evaluation.raw,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,Term.subst_unary,Term.subst,Fin.cases_zero] using Proof.allElim x h

def readTag {j : Nat} (h : Proof Δ (.eq (form x) (taggedAt j a)))
    (v : Proof Δ (.eq (Evaluation.raw a) b)) : Proof Δ (.eq (R x) (tagTerm j b)) :=
  (ContextRead.move ((Consistency.expand x).eqTrans h)).eqTrans ((Opening.tag j a).eqTrans
    (mapTwo .nodeCode (.refl _) v))
def readPair (l : Proof Δ (.eq (Evaluation.raw x) a)) (r : Proof Δ (.eq (Evaluation.raw y) b)) :
    Proof Δ (.eq (Evaluation.raw (pairedAt x y)) (pair a b)) :=
  (Verify.gateRaw true x y).eqTrans (mapTwo .pairCode l r)
def num (x : Term n) := Evaluation.raw (Consistency.num x)
def read0 (x y : Term n) : Proof Δ (.eq (R (joinCode 0 x y)) (joinCode 0 x y)) :=
  readTag (form0 x y) (readPair (readLiteral x) (readLiteral y))
def read1 (x y : Term n) : Proof Δ (.eq (R (joinCode 1 x y)) (joinCode 1 x y)) :=
  readTag (form1 x y) (readPair (readLiteral x) (readLiteral y))
def read2 (x y : Term n) : Proof Δ (.eq (R (joinCode 2 x y)) (joinCode 2 x y)) :=
  readTag (form2 x y) (readPair (readLiteral x) (readLiteral y))
def read3 (x : Term n) : Proof Δ (.eq (R (tagTerm 3 x)) (tagTerm 3 x)) :=
  readTag (form3 x) (readLiteral x)
def read4 (x : Term n) : Proof Δ (.eq (R (tagTerm 4 x)) (tagTerm 4 x)) :=
  readTag (form4 x) (readLiteral x)
def read5 (x y : Term n) : Proof Δ (.eq (R (joinCode 5 x y)) (joinCode 5 (num x) y)) :=
  readTag (form5 x y) (readPair (.refl _) (readLiteral y))
def read6 (x y : Term n) : Proof Δ (.eq (R (joinCode 6 x y)) (joinCode 6 (num x) (num y))) :=
  readTag (form6 x y) (readPair (.refl _) (.refl _))
def read7 (x y : Term n) : Proof Δ (.eq (R (joinCode 7 x y)) (joinCode 7 (num x) (num y))) :=
  readTag (form7 x y) (readPair (.refl _) (.refl _))
end Elevate
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer