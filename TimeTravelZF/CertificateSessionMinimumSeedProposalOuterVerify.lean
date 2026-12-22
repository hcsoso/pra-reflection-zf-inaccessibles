import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterTemplates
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

def first := baseT.programOf.apply₁ W
def up := incT.programOf.apply₃ W childL Quotation.left
def branches (b : Bool) := Program.comp (biT b).programOf
  (.cons W (.cons childL (.cons childR (.cons Quotation.left (.cons Quotation.right .nil)))))
def step := classify first up (branches false) (branches true)
def proof (z x : Term n) := Term.binary (Indexed.scan step) x z
def holds (z x : Term n) := good z x (proof z x)

def accept (h : Proof Δ (.eq (proof z x) p)) (v : Proof Δ (good z x p)) :
    Proof Δ (holds z x) :=
  .conjIntro v.conjLeft ((mapOne (course Base.proofStep) h).eqTrans v.conjRight)

def zero (h : Proof Δ (fresh z)) : Proof Δ (holds z nil) := by
  refine accept ((unfoldAt step _ _).eqTrans (initial step _ ?_)) (baseAt h)
  refine Proof.replaceArgs (.equation (.comp _ _ _)) ?_
  exact Fin.cases (depthAt _ _ _) (fun j => Fin.elim0 j)

def one (env : Proof Δ (fresh z)) (h : Proof Δ (holds z x)) :
    Proof Δ (holds z (next x)) := by
  refine accept ((unfoldAt step _ _).eqTrans (inc step _ _ _ ?_))
    (oneAt (p := proof z x) (.conjIntro env h))
  refine Proof.replaceArgs (.equation (.comp _ _ _)) ?_
  exact Fin.cases (depthAt _ _ _) (Fin.cases (left _ _ _ _ _ _)
    (Fin.cases (priorLeft _ _ _ _ _ _) (fun i => Fin.elim0 i)))

def both (b : Bool) (env : Proof Δ (fresh z)) (h : Proof Δ (holds z x))
    (k : Proof Δ (holds z y)) : Proof Δ (holds z (join (gate b) x y)) := by
  refine accept ((unfoldAt step _ _).eqTrans ?_)
    (twoAt b (p := proof z x) (q := proof z y) (.conjIntro (.conjIntro env h) k))
  have r : Proof Δ (gets step (branches b) (join (gate b) x y) z
      (.app (biT b).programOf (vec z x y (proof z x) (proof z y)))) := by
    refine Proof.replaceArgs (.equation (.comp _ _ _)) ?_
    exact Fin.cases (depthAt _ _ _) (Fin.cases (left _ _ _ _ _ _) (Fin.cases (right _ _ _ _ _ _ _)
      (Fin.cases (priorLeft _ _ _ _ _ _) (Fin.cases (priorRight _ _ _ _ _ _ _) (fun i => Fin.elim0 i)))))
  cases b with
  | false => exact bi step _ _ _ _ nodeHead.2 r
  | true => exact bi step _ _ _ _ pairHead.2 r

def extract (h : Proof Δ (holds (pair w g) x)) :
    Evaluation.quoted (Δ := Δ) w g x :=
  ⟨_,h.conjRight.eqTrans (mapTwo .nodeCode (pairFields.left _ _)
    (mapTwo .nodeCode (pairFields.right _ _) (.refl _)))⟩

def start (ctx : Proof Δ (envOk w g)) : Proof Δ (fresh (pair w g)) :=
  (mapTwo Context.valid (pairFields.right w g) (pairFields.left w g)).eqTrans ctx

end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer