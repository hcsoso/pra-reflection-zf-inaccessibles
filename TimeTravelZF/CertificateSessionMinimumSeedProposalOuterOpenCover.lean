import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenContexts
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
import TimeTravelZF.CertificateSessionMinimumSeedProposalStockAccess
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

namespace Opening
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


open ContextRead (move app)
open Consistency (expand form form9 form10 form11)
open SourceProgram.Checked (taggedAt pairedAt)
open Lowering
attribute [local irreducible] Arithmetic.Certificate.program
variable {g l r : Term n}

open TupleCode (first)
open TreeScan (present presentHead presentTail memTransport)
open ContextRead (input)
variable {P : Program 2} {z : Term n}
variable (part : Part)
variable {Q : Program 3}

def trivialGuard := constNat 3 1
def Plan.make (S : Supports .number P Q)
    {Γ : List (Formula 2)} {z : Term 2}
    (h : Proof Γ (.eq (.ternary Q z (ContextRead.input (.var 0) OpenCode.base OpenCode.start) (.var 0)) .one)) :
    Plan P Γ z where
  N := Q
  O := trivialGuard
  U := trivialGuard
  numbers := S
  objects := {
    rule := S.rule
    lift := by
      intro j Δ z x d i _ _ _
      exact Elevate.contexts _
    number := by intro j Δ z x d i l e; cases e
  }
  groups := {
    rule := S.rule
    lift := by intro j Δ z x d i e; cases e
    number := by intro j Δ z x d i l e; cases e
  }
  startN := h
  startO := constantAt 1 _
  startU := constantAt 1 _

def cover (S : Supports .number P Q)
    {Γ : List (Formula 2)} {z t : Term 2}
    (h : Proof Γ (.eq (.ternary Q z (ContextRead.input (.var 0) OpenCode.base OpenCode.start) (.var 0)) .one))
    (ok : Proof Γ (TreeSyntax.ok t))
    (child : Proof Γ (good P z OpenCode.context (Evaluation.lower t))) :
    Proof Γ (Route.holds P z (Evaluation.lower (OpenCode.assemble t))) :=
  holds (Plan.make S h) ok child
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer