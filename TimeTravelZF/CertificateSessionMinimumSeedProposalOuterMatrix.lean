import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterEmbedded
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

namespace Consistency
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Inaccessible Inaccessible.Induction
open BodyInduction (Closed holds)
open Quote.Embed (shape embedded)
variable {x y z a b : Term n}

open Quote.Embed (branch0 branch1 branch2 branch3 branch4 translated image imageRead)
open TreeScan.Rename (substituteTemplate)
open ZF.Bisimulation (templates same_scoped)
set_option maxHeartbeats 120000

def least (x : Term n) :
    Proof Δ (.eq (form (.unary AuxCode.least x)) (.unary EmbeddedCode.least x)) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e := take (imageRead (Quote.Embed.Least.closed (image closed) (Δ := Δ) .zero x))
  have a := unaryComp (Source.render templates) EmbeddedCode.leastZF σ (Δ := Δ) (.refl _)
  have b := (unaryComp EmbeddedCode.interpreted EmbeddedCode.leastZF σ (Δ := Δ)
    (.refl _)).eqTrans (Quote.Embed.interpreted _)
  exact (shift (a.eqTrans (renderOpen _))).eqTrans (e.eqTrans b.symmEq)

def matrix (h : Proof Δ (Uniform.admissible a b)) :
    Proof Δ (.eq (form (.binary AuxCode.matrix a b)) (.binary EmbeddedCode.matrix a b)) := by
  have e := take (translated closed .zero h)
  have l := unaryComp (Source.render templates) _ (slots a b) (Δ := Δ)
    (.refl (Quote.Expose.body a b))
  have r := (unaryComp EmbeddedCode.interpreted _ (slots a b) (Δ := Δ)
    (.refl (Quote.Expose.body a b))).eqTrans (Quote.Embed.interpreted _)
  exact (shift (l.eqTrans (renderOpen _))).eqTrans (e.eqTrans r.symmEq)

def atom (x y : Term n) :
    Proof Δ (.eq (form (.unary AuxCode.same (pair x y))) (.unary EmbeddedCode.sameP (pair x y))) := by
  let v := Term.unary (Source.atomP ZF.Bisimulation.same) (pair x y)
  have p : Proof Δ (holds test .zero v) := BodyInduction.move
    (substituteTemplate _ same_scoped x y) (Quote.Embed.fixed closed _ _ _)
  let σ : Fin 1 → Term n := Fin.cases (pair x y) Fin.elim0
  have a : Proof Δ (.eq (.unary AuxCode.same (pair x y)) (embedded v)) :=
    unaryComp TriggerKeys.embedCode _ σ (.refl _)
  have b : Proof Δ (.eq (.unary EmbeddedCode.sameP (pair x y)) (Quote.Embed.shape v)) :=
    (unaryComp EmbeddedCode.symbol _ σ (.refl _)).eqTrans (Quote.Embed.symbolic _)
  exact (shift a).eqTrans ((take p).eqTrans b.symmEq)

end Consistency
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer