import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterShape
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

def nil : Term n := .numeral (program (.zero 2))
def next (x : Term n) := Fuel.unary (program .succ) x
def join (f : Program 2) (x y : Term n) := Fuel.binary (program f) x y
def comp (j : Nat) (v : Term n) (f : Program 2) :=
  Formula.eq (.numeral (program f)) (cons (.numeral 3) (cons (.numeral (j+1)) v))

def head (q n : Nat) (f : Program n) (args : Arguments 2 n) (eq : n = q+1) :
    Proof Δ (comp q (.numeral (Coding.node (program f) (Certificate.args args))) (.comp f args)) := by
  subst n
  exact (nodeNumeral _ _).eqTrans (mapTwo .nodeCode (.refl _) (nodeNumeral _ _))

def nodeHead : Σ v : Term n, Proof Δ (comp 0 v .nodeCode) :=
  ⟨_,head _ _ _ _ rfl⟩

def pairHead : Σ v : Term n, Proof Δ (comp 2 v .pairCode) := by
  unfold pairCode ifLt apply₃
  exact ⟨_,head _ _ _ _ rfl⟩

def base : Proof Δ (.eq (raw (nil (n := n))) .zero) :=
  (unfoldAt Quotation.step _ _).eqTrans
    (initial Quotation.step _ (.equation (.zero _)))

def successor (x : Term n) : Proof Δ (.eq (raw (next x)) (.unary .succ (raw x))) :=
  (unfoldAt Quotation.step _ _).eqTrans
    (inc Quotation.step _ _ _ (unaryComp .succ _ _ (priorLeft _ _ _ _ _ _)))

def binary (x y : Term n) (j : Nat) (v : Term n) (f : Program 2) (e : Proof Δ (comp j v f)) :
    Proof Δ (.eq (raw (join f x y)) (.binary (if j = 0 then nodeCode else pairCode) (raw x) (raw y))) := by
  refine (unfoldAt Quotation.step _ _).eqTrans (bi Quotation.step _ _ _ _ e ?_)
  cases j <;> exact binaryComp _ _ _ _ (priorLeft _ _ _ _ _ _) (priorRight _ _ _ _ _ _ _)

end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer