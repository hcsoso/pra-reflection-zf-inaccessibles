import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenDown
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

def wrap (j : Nat) (i x : Term n) :
    Proof Δ (.eq (.binary (AuxCode.wrap j) (.unary .succ i) x)
      (tagTerm j (.binary (AuxCode.wrap j) i x))) := by
  let v := Scan.inputs i (.binary (AuxCode.wrap j) i x) x
  exact (recStep i x (.proj 0) (nodeCode.apply₂ (constNat 3 j) (.proj 1))).eqTrans
    (binaryComp .nodeCode _ _ v (constantAt j v) (.equation (.proj 1 v)))
def rows (i x : Term n) :
    Proof Δ (.eq (.binary AuxCode.rows (.unary .succ i) x)
      (targetJoin (Part.rep i) (.binary AuxCode.rows i x))) := by
  let a := Term.binary AuxCode.rows i x
  let v := Scan.inputs i a x
  have e := (recStep (Δ := Δ) i x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans
    (binaryComp AuxCode.link _ _ v (.equation (.proj 0 v)) (.equation (.proj 1 v)))
  exact e.eqTrans (wrapAt 9 (binaryComp .pairCode AuxCode.rep (.proj 1) (slots i a)
    ((Consistency.rawRep i a).eqTrans (Consistency.rawRep i .zero).symmEq)
    (.equation (.proj 1 _))))

def principal (i b : Term n) :=
  let v := R (part.below i b)
  match part with
  | .number => tagTerm 11 v
  | .object => tagTerm 10 v
  | .row => targetJoin (R (Part.rep i)) v
def principalEq (i b : Term n) :
    Proof Δ (.eq (R (part.below (.unary .succ i) b)) (principal part i b)) := by
  cases part with
  | number => exact (Rmap (wrap 11 i b)).eqTrans (unary 11 (form11 _))
  | object => exact (Rmap (wrap 10 i b)).eqTrans (unary 10 (form10 _))
  | row => exact (Rmap (rows i b)).eqTrans (both _ _)

def assemble (i b g l : Term n) :=
  AddressCode.cell 1 (part.instruction i b) g l AddressCode.nil
def node (i b g l : Term n) :=
  let v := R (part.below i b)
  match part with
  | .number => unaryCell 8 v (C g) l
  | .object => unaryCell 6 v (C g) l
  | .row => unaryCell 3 (pair (R (Part.rep i)) v) (C g) l

def nodeEq (i b g l : Term n) :
    Proof Δ (.eq (Evaluation.lower (assemble part i b g l)) (node part i b g (Evaluation.lower l))) := by
  cases part with
  | number => exact (mapOne lowerCode (cell 8 (AddressCode.quoted (Part.number.below i b)) g l)).eqTrans (TreeScan.Library.Encode.lowerWitnessN _ _ _)
  | object => exact (mapOne lowerCode (cell 6 (AddressCode.quoted (Part.object.below i b)) g l)).eqTrans (TreeScan.lowerWitness _ _ _)
  | row =>
    let a := AddressCode.quoted (Part.rep i)
    let v := AddressCode.quoted (Part.row.below i b)
    have e := (cell 3 (AddressCode.pair a v) g l (Δ := Δ)).eqTrans
      (mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
        (mapTwo .nodeCode (.refl _) (ContextRead.app true a v)) (.refl _))) (.refl _))
    exact (mapOne lowerCode e).eqTrans (TreeScan.lowerPass 3 (by decide) _ _ _)
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer