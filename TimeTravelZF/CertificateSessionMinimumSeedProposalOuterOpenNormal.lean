import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenCover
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

namespace NumberLift
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open Script.Scan (nonzeroTerm liveEq)
open Transfer Aux Aux.Replay
open Translation (lhsLt rhsLt)
open Indexed (W fetch)
open Substitution (lift)
open Opening (R C Rmap Cmap)
open Target (l r)
open RenameCode (shift)
variable {x y a b d m i j w z k u v : Term n} {p q s : Program 2} {f g : Program 3}

set_option maxHeartbeats 140000

open Elevate (num joinMap tagMap Miss)
open SourceProgram.Checked (taggedAt pairedAt)
open LiftNumber (numStep numP stepFor)
open Translation (split)

def fixed (x : Term n) := Formula.eq (R x) x
def term (x : Term n) := Formula.eq (num x) x
def numMap (e : Proof Δ (.eq x y)) : Proof Δ (.eq (num x) (num y)) :=
  ContextRead.move (mapTwo SourceProgram.termP e (.refl .zero))
def rewrite (e : Proof Δ (.eq x y)) (h : Proof Δ (fixed y)) : Proof Δ (fixed x) :=
  (Rmap e).eqTrans (h.eqTrans e.symmEq)
def termRewrite (e : Proof Δ (.eq x y)) (h : Proof Δ (term y)) : Proof Δ (term x) :=
  (numMap e).eqTrans (h.eqTrans e.symmEq)

def extract {j : Nat} (h : Proof Δ (.eq (Consistency.num x) (taggedAt j a)))
    (v : Proof Δ (.eq (Evaluation.raw a) b)) : Proof Δ (.eq (num x) (tagTerm j b)) :=
  (ContextRead.move h).eqTrans ((Opening.tag j a).eqTrans (tagMap j v))
def variableAt (i : Term n) : Proof Δ (term (tagTerm 0 i)) :=
  extract (SourceProgram.Checked.varEq i .zero) (Elevate.readLiteral i)
def zeroAt (i : Term n) : Proof Δ (.eq (num (tagTerm 1 i)) (tagTerm 1 .zero)) := by
  have e := (SourceProgram.Checked.litEq (Δ := Δ) i .zero).eqTrans
    (SourceProgram.Checked.fixedBinary .nodeCode (program (Source.Quote.lit 1))
      (program (Source.Quote.lit 0)))
  exact extract (j := 1) e (Opening.lit 0)
def succAt (i : Term n) : Proof Δ (.eq (num (tagTerm 2 i)) (tagTerm 2 (num i))) :=
  extract (SourceProgram.Checked.succEq i .zero) (.refl _)
def plusAt (x y : Term n) : Proof Δ (.eq (num (joinCode 3 x y)) (joinCode 3 (num x) (num y))) :=
  extract (SourceProgram.Checked.plusEq x y .zero) (Elevate.readPair (.refl _) (.refl _))
def timesAt (x y : Term n) : Proof Δ (.eq (num (joinCode 4 x y)) (joinCode 4 (num x) (num y))) :=
  extract (SourceProgram.Checked.timesEq x y .zero) (Elevate.readPair (.refl _) (.refl _))

def next (h : Proof Δ (term x)) : Proof Δ (term (tagTerm 2 x)) :=
  (succAt _).eqTrans (tagMap 2 h)
def plus (h : Proof Δ (term x)) (k : Proof Δ (term y)) : Proof Δ (term (joinCode 3 x y)) :=
  (plusAt _ _).eqTrans (joinMap 3 h k)
def times (h : Proof Δ (term x)) (k : Proof Δ (term y)) : Proof Δ (term (joinCode 4 x y)) :=
  (timesAt _ _).eqTrans (joinMap 4 h k)
def row (i : Term n) (h : Proof Δ (term x)) : Proof Δ (fixed (joinCode 5 x i)) :=
  (Elevate.read5 _ _).eqTrans (joinMap 5 h (.refl _))
def same (h : Proof Δ (term x)) (k : Proof Δ (term y)) : Proof Δ (fixed (joinCode 6 x y)) :=
  (Elevate.read6 _ _).eqTrans (joinMap 6 h k)
def less (h : Proof Δ (term x)) (k : Proof Δ (term y)) : Proof Δ (fixed (joinCode 7 x y)) :=
  (Elevate.read7 _ _).eqTrans (joinMap 7 h k)
def neg (h : Proof Δ (fixed x)) : Proof Δ (fixed (tagTerm 8 x)) :=
  (Opening.unary 8 (Consistency.form8 _)).eqTrans (tagMap 8 h)
def both (h : Proof Δ (fixed x)) (k : Proof Δ (fixed y)) : Proof Δ (fixed (targetJoin x y)) :=
  (Opening.both _ _).eqTrans (joinMap 9 h k)
def obj (h : Proof Δ (fixed x)) : Proof Δ (fixed (tagTerm 10 x)) :=
  (Opening.unary 10 (Consistency.form10 _)).eqTrans (tagMap 10 h)
def bind (h : Proof Δ (fixed x)) : Proof Δ (fixed (tagTerm 11 x)) :=
  (Opening.unary 11 (Consistency.form11 _)).eqTrans (tagMap 11 h)
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer