import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenInstance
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

variable {g l r : Term n}
def R (x : Term n) := Evaluation.raw (AddressCode.quoted x)
def C (g : Term n) := Evaluation.raw (pack g)
def Rmap (h : Proof Δ (.eq x y)) : Proof Δ (.eq (R x) (R y)) :=
  ContextRead.move (mapOne AddressCode.quote h)
def Cmap (h : Proof Δ (.eq x y)) : Proof Δ (.eq (C x) (C y)) :=
  ContextRead.move (mapTwo packCtx h (.refl .zero))

def push (x g : Term n) :
    Proof Δ (.eq (C (cons x g)) (cons (R x) (C g))) := by
  let c := constNat 1 (program (Source.Quote.lit 0))
  let σ := Scan.inputs x (.binary packCtx g .zero) .zero
  have e := (foldCons (Δ := Δ) c packStep x g .zero).eqTrans
    (binaryComp (AddressCode.combine .nodeCode) _ _ σ
      (unaryComp AddressCode.quote _ σ (.equation (.proj 0 σ)))
      (.equation (.proj 1 σ)))
  exact (ContextRead.move e).eqTrans (ContextRead.app false (AddressCode.quoted x) (pack g))

def lit (j : Nat) : Proof Δ (.eq (Evaluation.raw (.numeral (program (Source.Quote.lit j)))) (.numeral j)) := by
  induction j with
  | zero => exact Verify.base
  | succ j ih =>
    let a := program (Source.Quote.lit j)
    have t := nodeNumeral (Δ := Δ) a 0
    have s := (nodeNumeral (Δ := Δ) (program .succ) _).eqTrans (mapTwo .nodeCode (.refl _) t)
    have r := (nodeNumeral (Δ := Δ) 1 _).eqTrans (mapTwo .nodeCode (.refl _) s)
    exact (ContextRead.move ((nodeNumeral 3 _).eqTrans (mapTwo .nodeCode (.refl _) r))).eqTrans
      ((Verify.successor _).eqTrans (mapOne .succ ih))

def label (j : Nat) (x : Term n) :
    Proof Δ (.eq (Evaluation.raw (AddressCode.label j x)) (tagTerm j (Evaluation.raw x))) :=
  (ContextRead.app false _ x).eqTrans (mapTwo .nodeCode (lit j) (.refl _))
def tag (j : Nat) (x : Term n) :
    Proof Δ (.eq (Evaluation.raw (taggedAt j x)) (tagTerm j (Evaluation.raw x))) :=
  (Verify.gateRaw false _ x).eqTrans (mapTwo .nodeCode (lit j) (.refl _))
def unary (j : Nat) (h : Proof Δ (.eq (form (tagTerm j x)) (taggedAt j (form x)))) :
    Proof Δ (.eq (R (tagTerm j x)) (tagTerm j (R x))) :=
  (ContextRead.move ((Consistency.expand _).eqTrans h)).eqTrans ((tag j _).eqTrans
    (mapTwo .nodeCode (.refl _) (ContextRead.move (Consistency.expand x).symmEq)))
def both (a b : Term n) :
    Proof Δ (.eq (R (targetJoin a b)) (targetJoin (R a) (R b))) :=
  (ContextRead.move ((Consistency.expand _).eqTrans (form9 a b))).eqTrans ((tag 9 _).eqTrans
    (mapTwo .nodeCode (.refl _) ((Verify.gateRaw true _ _).eqTrans
      (mapTwo .pairCode (ContextRead.move (Consistency.expand a).symmEq) (ContextRead.move (Consistency.expand b).symmEq)))))

def cell (j : Nat) (x g l : Term n) :
    Proof Δ (.eq (Evaluation.raw (AddressCode.one j x g l)) (unaryCell j (Evaluation.raw x) (C g) (Evaluation.raw l))) := by
  let a := AddressCode.label j x
  let s := Term.numeral (n := n) (program (Source.Quote.lit 1))
  have f := (ContextRead.app true a (pack g) (Δ := Δ)).eqTrans (mapTwo .pairCode (label j x) (.refl _))
  have h := (ContextRead.app true s (AddressCode.pair a (pack g)) (Δ := Δ)).eqTrans
    (mapTwo .pairCode (lit 1) f)
  exact (ContextRead.app false (AddressCode.pair s (AddressCode.pair a (pack g))) (AddressCode.pair l AddressCode.nil)).eqTrans
    (mapTwo .nodeCode h ((ContextRead.app true l AddressCode.nil).eqTrans (mapTwo .pairCode (.refl _) Verify.base)))
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer