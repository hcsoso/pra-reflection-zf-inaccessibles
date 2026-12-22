import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterCovered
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

open Template.Unfold (arity applyRead finish skip hit grow)
open Base.Equations (rows)
open SourceProgram.Checked (runOk)
def both (f x y : Term n) := appCode (.numeral 2) f (cons x (cons y .zero))

def binary (f x y a b c : Term n) :
    Proof Δ (.eq (.binary Base.Equations.result (apply3 (PathCode.binary f x y) a b c) (.numeral 2))
      (both f (apply3 x a b c) (apply3 y a b c))) := by
  let u := PathCode.binary f x y
  let w : Term n := .numeral 3
  let A := vector a b c
  have fn := Template.Unfold.symbol (Δ := Δ) w u A 2
  have e := MP.right fn
  have rest := MP.right e
  have m := (grow (Δ := Δ) w A x (cons y .zero)).eqTrans
    (mapTwo .nodeCode (.refl _) ((grow w A y .zero).eqTrans
      (mapTwo .nodeCode (.refl _) (Template.Unfold.empty _ _))))
  have row := (binaryComp rows _ _ _ (MP.right rest)
    (pairAt (arity w u A 2) (Template.Unfold.vector w u A 2))).eqTrans m
  have out := applyRead (MP.left e) (MP.left rest) row
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left fn) out)))

def change (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (expression w x))
    (sym : Proof Δ (symbolOk (.numeral 2) e))
    (h : Proof Δ (.eq (cat p (cons t r)) a)) (k : Proof Δ (.eq (cat p (cons u r)) b))
    (l : Proof Δ (argsOk w a (.numeral 2))) (q : Proof Δ (argsOk w b (.numeral 2)))
    (eq : Row Δ w g (equals t u)) (src : Row Δ w g (equals x (appCode (.numeral 2) e a))) :
    Row Δ w g (equals x (appCode (.numeral 2) e b)) := by
  have hh := (mapOne .rightCode (mapTwo (Indexed.scan Expression.step) h (.refl w))).eqTrans l
  have kk := (mapOne .rightCode (mapTwo (Indexed.scan Expression.step) k (.refl w))).eqTrans q
  let s := src.cast (Template.pairMove 1 (.refl _) (ClaimCode.Path.appMove _ _ h.symmEq))
  exact (CompileTerm.Checked.stepRow ctx ok sym hh kk eq s).cast
    (Template.pairMove 1 (.refl _) (ClaimCode.Path.appMove _ _ k))

def applyZero (h : Ready Δ w g a b c) (sym : Proof Δ (symbolOk (.numeral 2) e)) :
    Row Δ w g (equals (apply3 (PathCode.binary e (.numeral (program (.zero 3)))
      (.numeral (program (.zero 3)))) a b c) (SourceProgram.Checked.run e)) := by
  let f := Term.numeral (n := n) (program (.zero 3))
  let y := apply3 f a b c
  have s := fixedSymbol (Δ := Δ) (.zero 3)
  have hy := applied h s
  have hx := applied h (SeedSymbols.callTwo sym s s)
  have z := Assembly.literalOk (Δ := Δ) w
  have ok := consArgs hy (consArgs hy (nilArgs w))
  have mid := consArgs z (consArgs hy (nilArgs w))
  have last := consArgs z (consArgs z (nilArgs w))
  let init : Row Δ w g (equals (apply3 (PathCode.binary e f f) a b c) (both e y y)) :=
    ⟨_,equationRow h.ctx hx (applicationOk sym ok) (binary _ _ _ _ _ _)⟩
  let raw := Template.Standard.applyFixed
    (directValid (xs := Safe.args3 a b c)
      (Fin.cases h.node (Fin.cases h.left (Fin.cases h.right (fun j => Fin.elim0 j)))))
    (fromEnv h.ctx) (show Proof [] (.eq (.app (.zero 3) Term.var) .zero) from .equation (.zero _))
  let eq : Row Δ w g (equals y zeroCode) := raw.cast
    (Template.pairMove 1 (.refl _) (Template.Standard.zero (direct (Safe.args3 a b c))))
  let first := change h.ctx hx sym (catNil _) (catNil _) ok mid eq init
  exact change h.ctx hx sym ((catCons zeroCode .zero _).eqTrans (mapTwo .nodeCode (.refl _) (catNil _)))
    ((catCons zeroCode .zero _).eqTrans (mapTwo .nodeCode (.refl _) (catNil _))) mid last eq first
end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer