import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterPositive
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

namespace Positive
open Safe (hit)
variable {e p q t u : Term 2}

def indexStep (p t e : Term n) : Proof Δ (.eq (index (cons p t) e)
    (PathCode.either 3 (offer p e) (index t e))) := by
  let σ := Safe.args3 p (index t e) e
  have h := termEq (Δ := Δ) σ (PathCode.either 3 PathCode.offer (.var 1))
  simp only [PathCode.either,PathCode.guard,PathCode.offer,PathCode.branch,PathCode.binary,
    GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,numberSubst,Term.subst] at h
  exact (foldCons _ _ _ _ _).eqTrans h

def firstHit (h : Evaluation.Ready Γ w g a b c)
    (s : Proof Γ (symbolOk (.numeral 3) e)) (t : Term 2)
    (r : Row Γ w g (equals (apply3 (.binary PathCode.travel p e) a b c) a)) :
    Row Γ w g (hit (index (cons p t) e) a b c) := by
  have x := SeedSymbols.offer p s
  have y := SeedSymbols.index t s
  have d := acceptRule h.ctx (SeedSymbols.travel p s) h.node h.left h.right
  let k : Row Γ w g (hit (offer p e) a b c) :=
    ⟨_,applyRow h.ctx (Safe.hitOk x h.node h.left h.right) d.check r.check⟩
  exact (Safe.eitherAt false h.ctx x y h.node h.left h.right k).cast
    (Safe.Bundle.mapHit (indexStep _ _ _).symmEq (.refl _) (.refl _) (.refl _))

def suffix (x : Term n) : Σ xs : Term n, Proof Δ (.eq (Route.paths x) (cons .zero xs)) := by
  let σ := slots x (.unary (Program.table PathCode.step) x)
  have intro (f : Program 2) (e : Proof Δ (.eq (Route.paths x)
      (.app (nodeCode.apply₂ (.zero 2) f) σ))) : Σ xs : Term n, Proof Δ (.eq (Route.paths x) (cons .zero xs)) :=
    ⟨.app f σ,e.eqTrans (binaryComp .nodeCode _ _ σ (.equation (.zero σ)) (.refl _))⟩
  exact intro _ (Unary.courseEq PathCode.step x)

def literal (x : Term n) := SourceProgram.Checked.AllowanceRead.target (Evaluation.lower x)
def atRoot (h : Proof Γ (TreeSyntax.ok e)) (ctx : Proof Γ (envOk w g))
    (hb : Proof Γ (expression w b)) (hc : Proof Γ (expression w c)) :
    Row Γ w g (hit (PathCode.table e) (literal e) b c) := by
  have s := TreeSyntax.recognized h
  have r : Evaluation.Ready Γ w g (literal e) b c := ⟨ctx,numeralOk _ _,hb,hc⟩
  let v := Evaluation.startAt r s (Verify.apply ctx h)
  let z := PathCode.start e
  have j : Proof Γ (.eq (.binary PathCode.travel .zero z) z) :=
    (foldNil (.proj 0) _ _).eqTrans (.equation (.proj 0 _))
  let ks := suffix (Δ := Γ) (Evaluation.lower e)
  have p := (Evaluation.pathsEq (Δ := Γ) e).eqTrans ks.2
  let l := firstHit r (SeedSymbols.start s) ks.1 (p := .zero) (v.cast
    (Evaluation.move _ _ _ j.symmEq (.refl _)))
  exact l.cast (Safe.Bundle.mapHit (mapTwo PathCode.index p.symmEq (.refl _)) (.refl _) (.refl _) (.refl _))

end Positive
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer