import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRead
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

namespace Evaluation
variable {a b c w g x y z : Term n}

def move (a b c : Term n) (s : Proof Δ (.eq x y)) (r : Proof Δ (.eq t e)) :
    Proof Δ (.eq (eval x a b c t) (eval y a b c e)) :=
  Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode s (.refl _)))) (mapOne Target.numerals r)

def select (d f k u v : Term n)
    (l : Row Δ w g (eval (PathCode.unary f x) a b c u))
    (r : Row Δ w g (eval (PathCode.unary k x) a b c v)) :
    Row Δ w g (eval (PathCode.unary (Traversal.choose d f k) x) a b c
      (.ternary .ifZero d u v)) := by
  refine ⟨.ternary .ifZero d l.code r.code,casesOf (zeroCases d) ?_ ?_⟩
  · have pick := fun (x y : Term n) =>
      (mapThree .ifZero (Δ := Formula.eq d .zero :: Δ) assumeEq (.refl x) (.refl y)).eqTrans (zeroBranch _ _)
    refine (mapOne (course Base.proofStep) (pick _ _)).eqTrans ((PRA.under _ l.check).eqTrans ?_)
    refine mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (move _ _ _ ?_ (pick _ _).symmEq))
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (pick _ _).symmEq (.refl _)))
  · have pick := fun (x y : Term n) =>
      (mapThree .ifZero (Δ := Formula.eq d (.unary .succ (.unary .pred d)) :: Δ) assumeEq
        (.refl x) (.refl y)).eqTrans (succBranch _ _ _)
    refine (mapOne (course Base.proofStep) (pick _ _)).eqTrans ((PRA.under _ r.check).eqTrans ?_)
    refine mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (move _ _ _ ?_ (pick _ _).symmEq))
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (pick _ _).symmEq (.refl _)))

def turn (h : Ready Δ w g a b c) (d : Term n)
    (sym : Proof Δ (symbolOk (.numeral 3) x)) (v : Row Δ w g (eval x a b c t)) :
    Row Δ w g (eval (PathCode.turn d x) a b c (Route.child d t)) := by
  have s := SeedSymbols.callOne (fixedSymbol .pred) sym
  have ok := SeedSymbols.callOne (fixedSymbol .rightCode) s
  let r := one h .rightCode s (one h .pred sym v)
  exact select d _ _ _ _ (one h .leftCode ok r) (one h .rightCode ok r)

def travelPart (d p e : Term n) :
    Proof Δ (.eq (.binary PathCode.travel (cons d p) e)
      (PathCode.turn d (.binary PathCode.travel p e))) := by
  let σ := Safe.args3 d (.binary PathCode.travel p e) e
  have step := termEq (Δ := Δ) σ (PathCode.turn (.var 0) (.var 1))
  simp only [PathCode.turn,Traversal.choose,PathCode.unary,GateCode.app,cons,
    Term.subst_ternary,Term.subst_binary,numberSubst,Term.subst] at step
  exact (foldCons (.proj 0) _ d p e).eqTrans step

end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer