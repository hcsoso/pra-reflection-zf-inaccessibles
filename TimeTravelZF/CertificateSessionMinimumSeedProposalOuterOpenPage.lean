import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenSupport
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

def index (d i : Term n) := Term.binary .sub d (.unary .succ i)
def page (x d i : Term n) := CodeValidity.state part x (index d i)
def now (x d i : Term n) := frame (CodeValidity.state part x (.binary .sub d i))
structure Page (Δ : List (Formula n)) (x d i : Term n) where
  count : Proof Δ (.eq (TupleCode.first (page part x d i)) (.unary .succ i))
  body : Proof Δ (.eq (baseOf (page part x d i)) (baseOf x))
  mem : Proof Δ (present (C (contextAt part x d i)) (principal part i (baseOf x)))
  child : Proof Δ (.eq (now part x d i) (part.push i (baseOf x) (contextAt part x d i)))
  op : Proof Δ (.eq (CodeValidity.opcode part (page part x d i)) (part.instruction i (baseOf x)))

def opMap (h : Proof Δ (.eq a i)) (k : Proof Δ (.eq b x)) :
    Proof Δ (.eq (part.instruction a b) (part.instruction i x)) := by
  have e := mapOne AddressCode.quote (mapTwo part.action h k)
  cases part with
  | number => exact mapTwo (AddressCode.combine .nodeCode) (.refl _) e
  | object => exact mapTwo (AddressCode.combine .nodeCode) (.refl _) e
  | row => exact mapTwo (AddressCode.combine .nodeCode) (.refl _) (mapTwo
      (AddressCode.combine .pairCode) (mapOne AddressCode.quote (mapTwo AuxCode.rep h (.refl .zero))) e)
def pushMap (g : Term n) (h : Proof Δ (.eq a i)) (k : Proof Δ (.eq b x)) :
    Proof Δ (.eq (part.push a b g) (part.push i x g)) := by
  have e := mapTwo part.action h k
  cases part with
  | number => exact mapTwo .nodeCode e (.refl _)
  | object => exact mapTwo .nodeCode e (.refl _)
  | row => exact mapTwo .nodeCode (mapTwo AuxCode.rep h (.refl .zero)) (mapTwo .nodeCode e (.refl _))

def locate (h : Proof Δ (guard part Q z x d))
    (lt : Proof Δ (Internal.lower d (.unary .succ i))) : Page part Δ x d i := by
  have f := (seedAll part x (index d i)).impElim h.conjRight.conjLeft
  have e := f.conjLeft.eqTrans ((mapTwo .sub (h.conjLeft.eqTrans lt.symmEq)
    (.refl (index d i))).eqTrans (cancelAdd _ _))
  have b := f.conjRight.conjLeft
  have pred := (mapOne .pred e).eqTrans (predSucc _)
  have read := (Rmap (mapTwo part.action e b)).eqTrans (principalEq part i (baseOf x))
  have g := frameMap (mapTwo (TupleCode.run part.down) (posDiff lt) (.refl x))
  have child := g.eqTrans ((nextFrame part x _).eqTrans (pushMap part _ pred b))
  exact ⟨e,b,memTransport (.refl _) read.symmEq f.conjRight.conjRight,child,opMap part pred b⟩
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer