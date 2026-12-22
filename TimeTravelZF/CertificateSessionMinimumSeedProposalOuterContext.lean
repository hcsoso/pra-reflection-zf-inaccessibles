import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterRep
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

attribute [local irreducible] Arithmetic.Certificate.program
namespace ContextRead
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open SourceProgram (tagged paired literal)
open Translation (lhsLt rhsLt fromLeft fromRight fromTail)
open Indexed (W fetch scan)
open Verify.Grammar (tagOk pairOk literalOk fixedLit fixedNum)
open Verify (gate)
variable {x y a b d : Term n} {p q s : Program 2}

open OpenCode (Part)
open TupleCode (rest stack run)
open Sequence (headEq restEq)
open CodeValidity (saved backEq)
open Evaluation (raw)
open AddressCode (pack packCtx packStep)
open Verify (gate)
set_option maxHeartbeats 90000

variable {g : Term n}
def atZero (part : Part) (d a g : Term n) (e : Proof Δ (.eq d .zero))
    (k : Proof Δ (.eq (TreeScan.ctx (raw t))
      (raw (pack (TupleCode.ctx (CodeValidity.state part (input d a g) d)))))) :
    Proof Δ (.eq (TreeScan.ctx (raw (returning part (input d a g) d t))) (raw (pack g))) := by
  let x := input d a g
  have r := (substitute part x t e).eqTrans
    (headEq (Sequence.base Part.back (cons t (stack (CodeValidity.state part x .zero)))))
  have down := (mapTwo (TupleCode.run part.down) e (.refl x)).eqTrans (Sequence.base part.down x)
  have z := headEq (restEq (restEq down))
  exact (ctxMap (move r)).eqTrans (k.eqTrans (move (mapTwo packCtx z (.refl _))))

def number (d a g : Term n) (h : Proof Δ (TreeSyntax.ok t))
    (k : Proof Δ (.eq (TreeScan.ctx (raw t))
      (raw (pack (TupleCode.ctx (CodeValidity.state .number (input d a g) d)))))) :
    Proof Δ (.eq (TreeScan.ctx (raw (returning .number (input d a g) d t))) (raw (pack g))) := by
  refine casesOf (zeroCases d) ?_ ?_
  · exact atZero .number d a g assumeEq (PRA.under _ k)
  · exact (ctxMap (move (substitute .number (input d a g) t assumeEq))).eqTrans
      (positive .number (.unary .pred d) a g (PRA.under _ h))

open OpenCode (base rowsTerm payloadTerm start numbersCtx objectsCtx rowsCtx middle obj neg)
def assemble {u : Term 2} (h : Proof Γ (TreeSyntax.ok u)) :
    Proof Γ (.eq (TreeScan.ctx (raw (OpenCode.assemble u))) (raw (pack start))) := by
  have v := TreeSyntax.resume .row (.var 0) payloadTerm objectsCtx
    (TreeSyntax.unpackOk OpenCode.least OpenCode.rest rowsCtx (TreeSyntax.unpackOk obj neg middle h))
  have hv := TreeSyntax.resume .object Uniform.width rowsTerm numbersCtx v
  exact number (.var 0) OpenCode.base start hv
    (positive .object (d := Uniform.width) (.var 0) rowsTerm numbersCtx v)

def quoted (h : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (.eq (AddressCode.quoted (.binary (AuxCode.wrap 11) (.var 0) OpenCode.base)) bad) :=
  (Consistency.expand _).eqTrans ((Consistency.badEq h).eqTrans
    (RootCode.yes _ _ (TreeSyntax.recognized
      (TreeSyntax.badShape (.var 0) (.var 1)))).symmEq)

def root (u : Term 2) (h : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (.eq (TreeScan.ctx (raw (Uniform.Fields.SeedScanner.address (TreeSyntax.guard u)))) (cons (raw bad) .zero)) := by
  have v := TreeSyntax.guarded (Δ := Γ) u
  have e : Proof Γ (.eq (Uniform.Fields.SeedScanner.address (TreeSyntax.guard u)) (OpenCode.assemble (TreeSyntax.guard u))) :=
    RootCode.yes _ _ (TreeSyntax.recognized (TreeSyntax.assemble v))
  exact (ctxMap (move e)).eqTrans ((assemble v).eqTrans
    ((packOne _).eqTrans (mapTwo .nodeCode (move (quoted h)) (.refl _))))
end ContextRead

namespace Positive
def context (u : Term 2) (h : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (.eq (TreeScan.ctx (Evaluation.lower (Uniform.Fields.SeedScanner.address (TreeSyntax.guard u))))
      (cons (Evaluation.raw bad) .zero)) :=
  (TreeScan.lowerContext _).eqTrans (ContextRead.root u h)
end Positive
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer