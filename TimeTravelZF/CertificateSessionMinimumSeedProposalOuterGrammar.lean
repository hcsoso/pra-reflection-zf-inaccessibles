import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterVerify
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
def code (t x y p q : Term n) :=
  Formula.imp (Formula.eq t nil).neg
    (.imp (Formula.conj (.eq t (next x)) (.eq p .one)).neg
      (.conj (.imp (Formula.eq t (join .nodeCode x y)).neg (.eq t (join .pairCode x y)))
        (.conj (.eq p .one) (.eq q .one))))
def test := Test.code (code (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4))
def step := Program.comp test
  (.cons Indexed.X (.cons childL (.cons childR (.cons Quotation.left (.cons Quotation.right .nil)))))
def valid (x : Term n) := Formula.eq (.binary (Indexed.scan step) x .zero) .one
def read (f : Program 2) (x : Term n) := Term.app f (Assembly.env step x .zero)
def check (t : Term n) :=
  code t (read childL t) (read childR t) (read Quotation.left t) (read Quotation.right t)
def inputs (t : Term n) :=
  vec t (read childL t) (read childR t) (read Quotation.left t) (read Quotation.right t)
def computed (t : Term n) :
    Proof Δ (.eq (.binary (Indexed.scan step) t .zero) (.app test (inputs t))) := by
  refine (unfoldAt step t .zero).eqTrans (Proof.replaceArgs (.equation (.comp _ _ _)) ?_)
  exact Fin.cases (sourceAt _ _ _) (Fin.cases (.refl _) (Fin.cases (.refl _)
    (Fin.cases (.refl _) (Fin.cases (.refl _) (fun i => Fin.elim0 i)))))

theorem specialize (t : Term n) :
    (code (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).subst (inputs t) = check t := by
  simp only [check,code,nil,next,join,Fuel.binary,Fuel.unary,Fuel.compose,cons,Formula.neg,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
  rfl
theorem free :
    QuantifierFree (code (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4)) :=
  .imp (.imp (.eq _ _) .falsum) (.imp (.imp (.conj (.eq _ _) (.eq _ _)) .falsum)
    (.conj (.imp (.imp (.eq _ _) .falsum) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))))

def decode (h : Proof Δ (valid x)) : Proof Δ (check x) := by
  rw [← specialize]
  exact (Test.correct _ free).take ((computed _).symmEq.eqTrans h)
def encode (h : Proof Δ (check x)) : Proof Δ (valid x) := by
  rw [← specialize] at h
  exact (computed _).eqTrans ((Test.correct _ free).give h)

def move (e : Proof Δ (.eq x y)) (h : Proof Δ (valid y)) : Proof Δ (valid x) :=
  (mapTwo (Indexed.scan step) e (.refl _)).eqTrans h

def zero : Proof Δ (valid (nil (n := n))) := by
  refine encode (.impIntro (.absurd ?_))
  exact .impElim (.logical (.premise .zero)) (.refl _)

def one (h : Proof Δ (valid x)) : Proof Δ (valid (next x)) := by
  have eq : Proof Δ (.eq (next x) (next (read childL (next x)))) := by
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (Verify.left _ _ _ _ _ _).symmEq (.refl _))))
  have a : Proof Δ (.eq (read Quotation.left (next x)) .one) := (priorLeft _ _ _ _ _ _).eqTrans h
  refine encode (.impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) ?_))))
  exact PRA.under _ (PRA.under _ (.conjIntro eq a))

def both (b : Bool) (h : Proof Δ (valid x)) (k : Proof Δ (valid y)) :
    Proof Δ (valid (join (gate b) x y)) := by
  let t := join (gate b) x y
  have eq : Proof Δ (.eq t (join (gate b) (read childL t) (read childR t))) := by
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (Verify.left _ _ _ _ _ _).symmEq
        (mapTwo .nodeCode (Verify.right _ _ _ _ _ _ _).symmEq (.refl _)))))
  have a : Proof Δ (.eq (read Quotation.left t) .one) := (priorLeft _ _ _ _ _ _).eqTrans h
  have c : Proof Δ (.eq (read Quotation.right t) .one) := (priorRight _ _ _ _ _ _ _).eqTrans k
  refine encode (.impIntro (.impIntro (PRA.under _ (PRA.under _ (.conjIntro ?_ (.conjIntro a c))))))
  cases b with
  | false => exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ eq)))
  | true => exact .impIntro (PRA.under _ eq)

end Grammar
end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer