import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterApply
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

def raw (x : Term n) := Term.binary (Indexed.scan Quotation.step) x .zero
def lower (x : Term n) := Term.unary lowerCode (raw x)
def lowerEq (x : Term n) : Proof Δ (.eq (.unary Quotation.lowered x) (lower x)) :=
  unaryComp lowerCode _ (Fin.cases x Fin.elim0 : Fin 1 → Term n) (binaryComp (Indexed.scan Quotation.step) (.proj 0) (.zero 1) (Fin.cases x Fin.elim0 : Fin 1 → Term n) (.equation (.proj 0 _)) (.equation (.zero _)))
def pathsEq (x : Term n) :
    Proof Δ (.eq (.unary PathCode.enumerate x) (Route.paths (lower x))) :=
  unaryComp PathCode.scan Quotation.lowered (Fin.cases x Fin.elim0 : Fin 1 → Term n) (lowerEq x)

def quoted (w g x : Term n) :=
  Row Δ w g (equals (SourceProgram.Checked.run x) (SourceProgram.Checked.AllowanceRead.target (raw x)))

def startWith (f : Program 1) (h : Ready Δ w g a b c) (sym : Proof Δ (symbolOk (.numeral 2) e))
    (v : quoted (Δ := Δ) w g e) :
    Row Δ w g (eval (PathCode.unary (.numeral (program f)) (PathCode.binary e (.numeral (program (.zero 3))) (.numeral (program (.zero 3))))) a b c (.unary f (raw e))) := by
  have z := fixedSymbol (Δ := Δ) (.zero 3)
  have sx := SeedSymbols.callTwo sym z z
  have p : Link Δ w g _ _ :=
    ⟨applied h sx, SourceProgram.Checked.runOk _ sym, applyZero h sym⟩
  have q : Link Δ w g _ _ := ⟨p.right,numeralOk _ _,v⟩
  exact one h f sx (Quote.chain h.ctx p q).row

def startAt (h : Ready Δ w g a b c) (sym : Proof Δ (symbolOk (.numeral 2) e))
    (v : quoted (Δ := Δ) w g e) :
    Row Δ w g (eval (PathCode.start e) a b c (lower e)) :=
  startWith lowerCode h sym v

end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer