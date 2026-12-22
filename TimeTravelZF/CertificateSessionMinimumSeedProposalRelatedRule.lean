import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterTicket
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenNumber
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
set_option maxHeartbeats 250000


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


open Structural (condition Kind)

open ChoiceCode (menu admit)

def admitRule (p : Program 1) (P : Program 2) {k : Kind} {x : Term n} (z : Term n)
    (h : Proof Δ (Structural.condition k x)) : Proof Δ (.eq (.binary (menu p P) z x) .one) :=
  admit (ChoiceCode.leavesWith p (ChoiceCode.extend (ChoiceCode.extraTests p) P)) z h

def always : Program 3 := Test.code (Formula.eq (Term.one (n := 3)) .one)
def alwaysOk (z x d : Term n) : Proof Δ (.eq (.ternary always z x d) .one) :=
  (Test.correct (Scan.inputs z x d) (.eq (.one) (.one))).give (.refl _)

def supportObjects (p : Program 1) (P : Program 2) : Supports .object (menu p P) always where
  rule := fun z h => admitRule p P z h
  lift _ _ _ := Elevate.contexts _
  number bad := nomatch bad

def supportGroups (p : Program 1) (P : Program 2) : Supports .row (menu p P) always where
  rule := fun z h => admitRule p P z h
  lift bad := nomatch bad
  number bad := nomatch bad

def fullPlan (p : Program 1) (P : Program 2) (h : Supports .number (menu p P) NumberLift.check)
    (z : Term 2) (ok : Proof Γ (Uniform.admissible (.var 0) (.var 1))) : Plan (menu p P) Γ z where
  N := NumberLift.check
  O := always
  U := always
  numbers := h
  objects := supportObjects p P
  groups := supportGroups p P
  startN := NumberLift.checkOk z ok
  startO := alwaysOk _ _ _
  startU := alwaysOk _ _ _

end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer