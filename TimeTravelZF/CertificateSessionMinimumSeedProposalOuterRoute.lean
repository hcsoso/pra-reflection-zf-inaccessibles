import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterDistinct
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

namespace Route
def child (b t : Term n) := Term.ternary .ifZero b (TreeScan.lhs t) (TreeScan.rhs t)
def step := Test.term (child (.var (n := 3) 0) (.var 1))
def travel := Lists.fold (.proj 0) step
def follow (p t : Term n) := Term.binary travel p t
def bit (b : Bool) := Term.numeral (n := n) b.toNat
def singleton (b : Bool) := cons (bit (n := n) b) .zero
def add (b : Bool) (xs : Term n) := Term.binary (PathCode.extend b) xs .zero

def nil (t : Term n) : Proof Δ (.eq (follow .zero t) t) :=
  (foldNil _ _ _).eqTrans (.equation (.proj 0 _))

def part (b p t : Term n) : Proof Δ (.eq (follow (cons b p) t) (child b (follow p t))) := by
  have h := termEq (Δ := Δ) (Safe.args3 b (follow p t) t) (child (.var 0) (.var 1))
  simp only [child,TreeScan.lhs,TreeScan.rhs,Script.Scan.tl,Term.subst_ternary,Term.subst_unary,Term.subst] at h
  exact (foldCons _ _ _ _ _).eqTrans h

def replace (b : Term n) (h : Proof Δ (.eq t e)) :
    Proof Δ (.eq (child b t) (child b e)) := by
  have l := mapOne .rightCode (mapOne .pred h)
  exact mapThree .ifZero (.refl _) (mapOne .leftCode l) (mapOne .rightCode l)

def snocLaw : Law where
  claim p b t := .eq (follow (cat p (cons b .zero)) t) (follow p (child b t))
  free _ _ _ := .eq _ _
  subst := by
    intros
    simp only [Formula.subst,follow,cat,cons,child,TreeScan.lhs,TreeScan.rhs,Script.Scan.tl,Term.subst_binary,
      Term.subst_ternary,Term.subst_unary,Term.subst_zero]

def snocRules : snocLaw.Rules where
  nil _ t := (mapTwo travel (catNil _) (.refl _)).eqTrans
    ((part _ _ _).eqTrans ((replace _ (nil t)).eqTrans (nil _).symmEq))
  cons _ _ _ _ ih := (mapTwo travel (catCons _ _ _) (.refl _)).eqTrans
    ((part _ _ _).eqTrans ((replace _ ih).eqTrans (part _ _ _).symmEq))

def snoc (b : Bool) (p t : Term n) :
    Proof Δ (.eq (follow (cat p (singleton b)) t) (follow p (child (bit b) t))) :=
  snocLaw.prove snocRules p (bit b) t

def bitEq (b : Bool) :
    Proof Δ (.eq (.numeral (n := n) (Coding.listCode Bool.toNat [b])) (singleton b)) := by
  rw [Coding.listCode_cons,Coding.listCode_nil]
  exact nodeNumeral _ _

def addNil (b : Bool) : Proof Δ (.eq (add (n := n) b .zero) .zero) :=
  (foldNil _ _ _).eqTrans (.equation (.zero _))

def addCons (b : Bool) (p t : Term n) :
    Proof Δ (.eq (add b (cons p t)) (cons (cat p (singleton b)) (add b t))) := by
  let σ := Safe.args3 p (add b t) .zero
  let ρ := slots p .zero
  have h := binaryComp Lists.append (.proj 0) _ ρ (Δ := Δ) (.equation (.proj 0 ρ))
    ((constantAt _ ρ).eqTrans (bitEq b))
  exact (foldCons _ _ _ _ _).eqTrans (binaryComp .nodeCode _ _ σ
    (binaryComp (Lists.append.apply₂ (.proj 0) (constNat 2 (Coding.listCode Bool.toNat [b]))) _ _ σ
      (.equation (.proj 0 σ)) (.equation (.proj 2 σ)) |>.eqTrans h) (.equation (.proj 1 σ)))

end Route
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer