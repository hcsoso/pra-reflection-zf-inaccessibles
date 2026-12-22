import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRun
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
open Indexed (fetch W)

def bundle (w g a b c e t q : Term n) :=
  pair (pair (pair w g) (pair a b)) (pair (pair c e) (pair t q))

def transport {A B C : Term n}
    (ha : Proof Δ (.eq a A)) (hb : Proof Δ (.eq b B)) (hc : Proof Δ (.eq c C))
    (s : Proof Δ (.eq x y)) (r : Proof Δ (.eq t e)) :
    Proof Δ (.eq (eval x a b c t) (eval y A B C e)) :=
  Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode s
      (mapTwo .nodeCode ha (mapTwo .nodeCode hb (mapTwo .nodeCode hc (.refl _)))))))
    (mapOne Target.numerals r)

def run (h : Ready Δ w g a b c) (p : Term n)
    (sym : Proof Δ (symbolOk (.numeral 3) e)) (r : Row Δ w g (eval e a b c t)) :
    Row Δ w g (eval (.binary PathCode.travel p e) a b c (Route.follow p t)) := by
  let z := bundle w g a b c e t r.code
  let l := pair (pair w g) (pair a b)
  let k := pair (pair c e) (pair t r.code)
  have L := pairFields.left (Γ := Δ) l k
  have R := pairFields.right (Γ := Δ) l k
  have P := (mapOne .leftCode L).eqTrans (pairFields.left _ _)
  have Q := (mapOne .rightCode L).eqTrans (pairFields.right _ _)
  have S := (mapOne .leftCode R).eqTrans (pairFields.left _ _)
  have T := (mapOne .rightCode R).eqTrans (pairFields.right _ _)
  have H0 : Proof Δ (.eq (width z) w) :=
    (mapOne .leftCode P).eqTrans (pairFields.left _ _)
  have H1 : Proof Δ (.eq (ctx z) g) :=
    (mapOne .rightCode P).eqTrans (pairFields.right _ _)
  have H2 : Proof Δ (.eq (node z) a) :=
    (mapOne .leftCode Q).eqTrans (pairFields.left _ _)
  have H3 : Proof Δ (.eq (left z) b) :=
    (mapOne .rightCode Q).eqTrans (pairFields.right _ _)
  have H4 : Proof Δ (.eq (right z) c) :=
    (mapOne .leftCode S).eqTrans (pairFields.left _ _)
  have H5 : Proof Δ (.eq (root z) e) :=
    (mapOne .rightCode S).eqTrans (pairFields.right _ _)
  have H6 : Proof Δ (.eq (val z) t) :=
    (mapOne .leftCode T).eqTrans (pairFields.left _ _)
  have H7 : Proof Δ (.eq (base z) r.code) :=
    (mapOne .rightCode T).eqTrans (pairFields.right _ _)
  have G : Proof Δ (good z) := by
    exact .conjIntro ((mapTwo Context.valid H1 H0).eqTrans h.ctx)
      (.conjIntro ((mapTwo Expression.valid H2 H0).eqTrans h.node)
        (.conjIntro ((mapTwo Expression.valid H3 H0).eqTrans h.left)
          (.conjIntro ((mapTwo Expression.valid H4 H0).eqTrans h.right)
            ((mapTwo Symbol.valid H5 (.refl _)).eqTrans sym))))
  have v : Proof Δ (start z) := .conjIntro G ((mapOne (course Base.proofStep) H7).eqTrans
    (r.check.eqTrans (mapTwo .nodeCode H0 (mapTwo .nodeCode H1 (transport H2 H3 H4 H5 H6))).symmEq))
  have u := ((prove p z).impElim v).conjRight
  exact ⟨code p z,u.eqTrans (mapTwo .nodeCode H0 (mapTwo .nodeCode H1 (transport H2 H3 H4
    (mapTwo PathCode.travel (.refl _) H5) (mapTwo Route.travel (.refl _) H6))))⟩

end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer