import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenStep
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

open Structural (condition Kind)
def good (P : Program 2) (z g l : Term n) :=
  Formula.conj (nonzeroTerm l) (.conj (.eq (TreeScan.ctx l) (C g)) (Route.holds P z l))
def guard (Q : Program 3) (z x d : Term n) :=
  Formula.conj (.eq (TupleCode.first x) d) (.conj (focus part x) (.eq (.ternary Q z x d) .one))
def contextAt (x d i : Term n) :=
  frame (CodeValidity.state part x (.binary .sub d (.unary .succ i)))
def argumentAt (x i : Term n) := R (part.below i (baseOf x))
variable {Q : Program 3}
structure Supports (stage : Part) (P : Program 2) (Q : Program 3) where
  rule {n : Nat} {Δ : List (Formula n)} {k : Structural.Kind} {x : Term n} (z : Term n) :
    Proof Δ (Structural.condition k x) → Proof Δ (.eq (.binary P z x) .one)
  lift {n : Nat} {Δ : List (Formula n)} {z x d i : Term n} :
    stage = .object → Proof Δ (guard .object Q z x d) → Proof Δ (Internal.lower d (.unary .succ i)) →
    let g := contextAt .object x d i
    Proof Δ (.eq (C (AddressCode.liftO g)) (imageOf Commute.targetLift (C g)))
  number {n : Nat} {Δ : List (Formula n)} {z x d i l : Term n} :
    stage = .number → Proof Δ (guard .number Q z x d) → Proof Δ (Internal.lower d (.unary .succ i)) →
    let g := contextAt .number x d i
    let a := argumentAt .number x i
    Proof Δ (present (C g) (tagTerm 11 a)) →
    Proof Δ (.eq (TreeScan.ctx l) (TreeScan.push a (C (AddressCode.liftN g)))) →
    Proof Δ (nonzeroTerm l) → Proof Δ (.eq (.binary P z (unaryCell 8 a (C g) l)) .one)

def trans (eg : Proof Δ (.eq g a)) (el : Proof Δ (.eq l b)) (h : Proof Δ (good P z a b)) :
    Proof Δ (good P z g l) :=
  .conjIntro (liveEq el.symmEq h.conjLeft) (.conjIntro
    ((ctxMap el).eqTrans (h.conjRight.conjLeft.eqTrans (Cmap eg.symmEq)))
    ((mapTwo (Route.test P) (.refl z) el).eqTrans h.conjRight.conjRight))

def branch {j : Nat} (k : j = 1 ∨ j = 3 ∨ j = 6 ∨ j = 8)
    (top : Proof Δ (.eq (.binary P z (unaryCell j a (C g) l)) .one))
    (child : Proof Δ (Route.holds P z l)) :
    Proof Δ (good P z g (unaryCell j a (C g) l)) :=
  .conjIntro (Structural.Build.positive _ _ _ _ _) (.conjIntro (cellContext _ _ _ _ _)
    (Route.unary P k top child))

def step (S : Supports part P Q) (h : Proof Δ (guard part Q z x d))
    (lt : Proof Δ (Internal.lower d (.unary .succ i)))
    (mem : Proof Δ (present (C (contextAt part x d i)) (principal part i (baseOf x))))
    (child : Proof Δ (good P z (part.push i (baseOf x) (contextAt part x d i)) l)) :
    Proof Δ (good P z (contextAt part x d i) (node part i (baseOf x) (contextAt part x d i) l)) := by
  cases part with
  | number =>
    have c := child.conjRight.conjLeft.eqTrans (Opening.push _ _)
    exact branch (by decide) (S.number rfl h lt mem c child.conjLeft) child.conjRight.conjRight
  | object =>
    have c := child.conjRight.conjLeft.eqTrans ((Opening.push _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (S.lift rfl h lt)))
    exact branch (by decide) (S.rule z (k := .witness)
      (Structural.Build.witness mem c child.conjLeft)) child.conjRight.conjRight
  | row =>
    have c := child.conjRight.conjLeft.eqTrans ((Opening.push _ _).eqTrans
      (mapTwo .nodeCode (.refl _) (Opening.push _ _)))
    exact branch (by decide) (S.rule z (k := .unpack)
      (Structural.Build.unpack mem c child.conjLeft)) child.conjRight.conjRight
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer