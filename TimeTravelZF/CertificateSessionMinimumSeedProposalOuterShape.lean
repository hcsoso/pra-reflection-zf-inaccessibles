import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStart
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

def app (q f args : Term n) := cons (.numeral 3) (cons q (cons f args))
def childL := MP.lhs Quotation.children
def childR := MP.lhs (MP.rhs Quotation.children)
variable (s : Program 2)
def left (x t q f z : Term n) :
    Proof Δ (gets s childL (app q f (cons x t)) z x) :=
  MP.left (MP.right (MP.right (MP.right (sourceAt _ _ _))))

def right (x y t q f z : Term n) :
    Proof Δ (gets s childR (app q f (cons x (cons y t))) z y) :=
  MP.left (MP.right (MP.right (MP.right (MP.right (sourceAt _ _ _)))))

def priorLeft (x t q f z : Term n) :
    Proof Δ (gets s Quotation.left (app q f (cons x t)) z (.binary (Indexed.scan s) x z)) :=
  prior (left _ _ _ _ _ _) (depthAt _ _ _) (WidthScan.less _
    (withinOf ((addComm _ _).eqTrans (MP.descend (nodeRightGap _ _)
      (MP.descend (nodeRightGap _ _) (MP.descend (nodeRightGap _ _) (nodeGap _ _)))).symmEq)))

def priorRight (x y t q f z : Term n) :
    Proof Δ (gets s Quotation.right (app q f (cons x (cons y t))) z (.binary (Indexed.scan s) y z)) :=
  prior (right _ _ _ _ _ _ _) (depthAt _ _ _) (WidthScan.less _
    (withinOf ((addComm _ _).eqTrans (MP.descend (nodeRightGap _ _)
      (MP.descend (nodeRightGap _ _) (MP.descend (nodeRightGap _ _)
        (MP.descend (nodeRightGap _ _) (nodeGap _ _))))).symmEq)))

def classify (zero next node pair : Program 2) :=
  ifZero.apply₃ (MP.lhs Indexed.X) zero
    (ifZero.apply₃ (pred.apply₁ (arity Indexed.X)) next
      (ifZero.apply₃ (pred.apply₁ (arity (MP.lhs payload))) node pair))

variable {A B C D : Program 2}
def initial (z : Term n)
    (h : Proof Δ (gets s A (.numeral (program (.zero 2))) z t)) :
    Proof Δ (gets s (classify A B C D) (.numeral (program (.zero 2))) z t) := by
  refine takeZero _ _ _ _ ?_ h
  exact MP.left ((sourceAt _ _ _).eqTrans (nodeNumeral 0 0))

def inc (z f x : Term n)
    (h : Proof Δ (gets s B (app .one f (cons x .zero)) z t)) :
    Proof Δ (gets s (classify A B C D) (app .one f (cons x .zero)) z t) := by
  have a := sourceAt (Δ := Δ) s (app .one f (cons x .zero)) z
  exact takeSucc _ _ _ _ (MP.left a) (takeZero _ _ _ _
    ((unaryComp .pred _ _ (MP.left (MP.right a))).eqTrans (predSucc _)) h)

def bi (z f x y : Term n) {j : Nat} {v : Term n}
    (e : Proof Δ (.eq f (cons (.numeral 3) (cons (.numeral (j+1)) v))))
    (h : Proof Δ (gets s (if j = 0 then C else D) (app (.numeral 2) f (cons x (cons y .zero))) z t)) :
    Proof Δ (gets s (classify A B C D) (app (.numeral 2) f (cons x (cons y .zero))) z t) := by
  let r := app (.numeral 2) f (cons x (cons y .zero))
  have a := sourceAt (Δ := Δ) s r z
  have m := MP.left (MP.right ((MP.left (MP.right (MP.right a))).eqTrans e))
  have u := (unaryComp .pred _ _ m).eqTrans (predSucc _)
  refine takeSucc _ _ _ _ (MP.left a) (takeSucc _ _ _ _
    ((unaryComp .pred _ _ (MP.left (MP.right a))).eqTrans (predSucc _)) ?_)
  cases j with
  | zero => exact takeZero _ _ _ _ u h
  | succ j => exact takeSucc _ _ _ _ u h

end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer