import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenRun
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

def empty (x : Term n) : Proof Δ (.eq (part.below .zero x) x) := by
  cases part with
  | number => exact (recBase x (.proj 0) (nodeCode.apply₂ (constNat 3 11) (.proj 1))).eqTrans (.equation (.proj 0 _))
  | object => exact (recBase x (.proj 0) (nodeCode.apply₂ (constNat 3 10) (.proj 1))).eqTrans (.equation (.proj 0 _))
  | row => exact (recBase x (.proj 0) (AuxCode.link.apply₂ (.proj 0) (.proj 1))).eqTrans (.equation (.proj 0 _))
variable {Γ : List (Formula 2)} {z b g d t : Term 2}
def descend (mem : Proof Γ (present (C g) (R (part.below d b)))) :
    Proof Γ (present (C (frame (part.saved d b g))) (R b)) := by
  let x := ContextRead.input d b g
  have e : Proof Γ (.eq x (cons d (cons b (cons g .zero)))) := .refl _
  have m := memTransport (Cmap (headEq (restEq (restEq e))))
    (Rmap (mapTwo part.action (headEq e) (headEq (restEq e)))) mem
  have f := (seedAll part x d).impElim m
  have c := f.conjLeft.eqTrans ((mapTwo .sub (headEq e) (.refl d)).eqTrans (diffSelf d))
  have a := f.conjRight.conjLeft.eqTrans (headEq (restEq e))
  exact memTransport (.refl _) (Rmap ((mapTwo part.action c a).eqTrans (empty part b)).symmEq)
    f.conjRight.conjRight

open OpenCode (rowsTerm payloadTerm numbersCtx objectsCtx rowsCtx middle obj)
def numbers : Proof Γ (present (C OpenCode.start) (R (Part.number.below (.var 0) OpenCode.base))) :=
  memTransport (Opening.push _ _) (.refl _) (presentHead _ _)
def objects : Proof Γ (present (C numbersCtx) (R (Part.object.below Uniform.width rowsTerm))) := by
  let σ := slots (Term.var (n := 2) 0) (.var 1)
  have e : Proof Γ (.eq OpenCode.base (Part.object.below Uniform.width rowsTerm)) :=
    binaryComp (AuxCode.wrap 10) _ _ σ (unaryComp .succ _ σ (.equation (.proj 0 σ))) (.refl _)
  exact memTransport (.refl _) (Rmap e.symmEq) (descend .number numbers)
def groups : Proof Γ (present (C objectsCtx) (R (Part.row.below (.var 0) payloadTerm))) := by
  let σ := slots (Term.var (n := 2) 0) (.var 1)
  have e : Proof Γ (.eq rowsTerm (Part.row.below (.var 0) payloadTerm)) :=
    binaryComp AuxCode.rows _ _ σ (.equation (.proj 0 σ)) (.refl _)
  exact memTransport (.refl _) (Rmap e.symmEq) (descend .object objects)

def payloadEq : Proof Γ (.eq payloadTerm (targetJoin OpenCode.least OpenCode.rest)) := by
  let σ := slots (Term.var (n := 2) 0) (.var 1)
  have l := unaryComp AuxCode.least _ σ (Proof.equation (Δ := Γ) (.proj 0 σ))
  have k := wrapAt 8 (binaryComp AuxCode.signed _ _ σ (Proof.equation (Δ := Γ) (.proj 1 σ))
    (.equation (.zero σ)))
  exact wrapAt 9 (binaryComp .pairCode _ _ σ l
    (wrapAt 9 (binaryComp .pairCode AuxCode.matrix _ σ (.refl _) k)))
def mainPair : Proof Γ (present (C rowsCtx) (targetJoin (R OpenCode.least) (R OpenCode.rest))) :=
  memTransport (.refl _) ((Rmap payloadEq).eqTrans (both _ _)).symmEq (descend .row groups)
def subPair : Proof Γ (present (C middle) (targetJoin (R obj) (R OpenCode.neg))) :=
  memTransport ((Opening.push _ _).eqTrans (mapTwo .nodeCode (.refl _) (Opening.push _ _)))
    (both obj OpenCode.neg).symmEq (presentTail _ (presentHead _ _))
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer