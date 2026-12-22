import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterChecked
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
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

namespace Verify
open Indexed (W fetch)
open Quotation (arity payload children)
open Evaluation (raw quoted)
open SourceProgram.Checked (run ok runOk)
variable {a b c w g x y z : Term n}

namespace Grammar

def fixedLit (j : Nat) : Proof Δ (valid (.numeral (program (Source.Quote.lit j)))) := by
  induction j with
  | zero => exact zero
  | succ j ih =>
    let a := program (Source.Quote.lit j)
    have t := nodeNumeral (Δ := Δ) a 0
    have s := (nodeNumeral (Δ := Δ) (program .succ) _).eqTrans (mapTwo .nodeCode (.refl _) t)
    have r := (nodeNumeral (Δ := Δ) 1 _).eqTrans (mapTwo .nodeCode (.refl _) s)
    exact move ((nodeNumeral 3 _).eqTrans (mapTwo .nodeCode (.refl _) r)) (one ih)

def fixedJoin (b : Bool) (x y : Program 2)
    (h : Proof Δ (valid (.numeral (program x)))) (k : Proof Δ (valid (.numeral (program y)))) :
    Proof Δ (valid (.numeral (program ((gate b).apply₂ x y)))) :=
  move (SourceProgram.Checked.fixedBinary (gate b) _ _) (both b h k)

def fixedNum : Proof Δ (valid (.numeral (program (Source.Quote.num .zero)))) :=
  fixedJoin false (Source.Quote.lit 1) (Source.Quote.lit 0) (fixedLit 1) (fixedLit 0)

def literalOk (i : Term n) : Proof Δ (valid (.unary SourceProgram.literal i)) := by
  let A := valid (.unary SourceProgram.literal (.var (n := n+1) 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,valid,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_zero,Term.subst_unary,Term.subst,Fin.cases_zero]
      exact move (iterBase (program (.zero 2)) Fuel.step) zero
    · simp only [A,valid,atSuccessor,Formula.subst,Term.subst_binary,Term.subst_one,
        Term.subst_zero,Term.subst_unary,Term.subst,Fin.cases_zero]
      exact .impIntro (move (SourceProgram.Checked.next _) (one (.logical (.premise .zero))))
  simpa only [A,valid,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_zero,Term.subst_unary,Term.subst,Fin.cases_zero] using Proof.allElim i h

def tagOk (j : Nat) (h : Proof Δ (valid x)) : Proof Δ (valid (SourceProgram.Checked.taggedAt j x)) :=
  both false (fixedLit j) h
def pairOk (h : Proof Δ (valid x)) (k : Proof Δ (valid y)) :
    Proof Δ (valid (SourceProgram.Checked.pairedAt x y)) :=
  both true h k

end Grammar
end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer