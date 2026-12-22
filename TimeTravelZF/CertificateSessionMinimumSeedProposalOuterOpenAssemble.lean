import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenFocus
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

def unpack (S : Supports part P Q)
    (mem : Proof Δ (present (C g) (targetJoin (R a) (R b))))
    (child : Proof Δ (good P z (cons a (cons b g)) (Evaluation.lower l))) :
    Proof Δ (good P z g (Evaluation.lower (AddressCode.unpack a b g l))) := by
  let u := AddressCode.quoted a
  let v := AddressCode.quoted b
  have e := (cell 3 (AddressCode.pair u v) g l (Δ := Δ)).eqTrans
    (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) (ContextRead.app true u v)) (.refl _))) (.refl _))
  have c := child.conjRight.conjLeft.eqTrans ((Opening.push _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (Opening.push _ _)))
  exact Opening.trans (.refl _) ((mapOne lowerCode e).eqTrans (TreeScan.lowerPass 3 (by decide) _ _ _))
    (branch (by decide) (S.rule z (k := .unpack) (Structural.Build.unpack mem c child.conjLeft))
      child.conjRight.conjRight)

open OpenCode (rowsTerm payloadTerm numbersCtx objectsCtx rowsCtx middle obj)
variable {Γ : List (Formula 2)} {z t : Term 2}
structure Plan (P : Program 2) (Γ : List (Formula 2)) (z : Term 2) where
  N : Program 3
  O : Program 3
  U : Program 3
  numbers : Supports .number P N
  objects : Supports .object P O
  groups : Supports .row P U
  startN : Proof Γ (.eq (.ternary N z (ContextRead.input (.var 0) OpenCode.base OpenCode.start) (.var 0)) .one)
  startO : Proof Γ (.eq (.ternary O z (ContextRead.input Uniform.width rowsTerm numbersCtx) Uniform.width) .one)
  startU : Proof Γ (.eq (.ternary U z (ContextRead.input (.var 0) payloadTerm objectsCtx) (.var 0)) .one)

def assembled (S : Plan P Γ z) (ok : Proof Γ (TreeSyntax.ok t))
    (child : Proof Γ (good P z OpenCode.context (Evaluation.lower t))) :
    Proof Γ (good P z OpenCode.start (Evaluation.lower (OpenCode.assemble t))) := by
  have q := TreeSyntax.unpackOk OpenCode.least OpenCode.rest rowsCtx
    (TreeSyntax.unpackOk obj OpenCode.neg middle ok)
  have r := TreeSyntax.resume .row (.var 0) payloadTerm objectsCtx q
  have o := TreeSyntax.resume .object Uniform.width rowsTerm numbersCtx r
  exact resume .number S.numbers S.startN numbers o
    (resume .object S.objects S.startO objects r
      (resume .row S.groups S.startU groups q
        (unpack .row S.groups mainPair (unpack .row S.groups subPair child))))

def holds (S : Plan P Γ z) (ok : Proof Γ (TreeSyntax.ok t))
    (child : Proof Γ (good P z OpenCode.context (Evaluation.lower t))) :
    Proof Γ (Route.holds P z (Evaluation.lower (OpenCode.assemble t))) :=
  (assembled S ok child).conjRight.conjRight
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer