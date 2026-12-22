import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenPayload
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

attribute [local irreducible] Arithmetic.Certificate.program

open OpenCode (Part)
open Opening (baseOf frame)
variable (part : Part)

def grow (i x : Term n) := Formula.imp (fixed x) (fixed (part.below i x))
theorem growSub {r : Nat} (σ : Fin n → Term r) :
    (grow part i x).subst σ = grow part (i.subst σ) (x.subst σ) := by
  simp only [grow,fixed,R,Evaluation.raw,AddressCode.quoted,Part.below,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary]
def growStep (h : Proof Δ (fixed (part.below i x))) :
    Proof Δ (fixed (part.below (.unary .succ i) x)) := by
  cases part with
  | number => exact rewrite (Opening.wrap 11 i x) (bind h)
  | object => exact rewrite (Opening.wrap 10 i x) (obj h)
  | row => exact rewrite (Opening.rows i x) (both (rep i) h)

def growAll (i x : Term n) : Proof Δ (grow part i x) := by
  let A := grow part (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,growSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (rewrite (Opening.empty part x) assumeEq)
    · simp only [A,atSuccessor,growSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (growStep part (i := .var 0) (x := rise x)
        (.impElim (.logical (.premise (.succ .zero))) assumeEq)))
  simpa only [A,Formula.instantiate,growSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def core (h : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (fixed (.binary AuxCode.body m x)) :=
  rewrite (binaryComp AuxCode.rows _ _ (slots m x) (.equation (.proj 0 _)) (.refl _))
    ((growAll .row _ _).impElim (payload h))
def base (h : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (fixed (.binary AuxCode.base m x)) :=
  rewrite (binaryComp (AuxCode.wrap 10) _ _ (slots m x)
    (unaryComp .succ _ _ (.equation (.proj 0 _))) (.refl _))
    ((growAll .object _ _).impElim (core h))

def origin (m x : Term n) :=
  let b := Term.binary AuxCode.base m x
  ContextRead.input m b (cons (Part.number.below m b) .zero)
def valid (x : Term n) := Formula.conj (fixed (baseOf x)) (canonical (Opening.frame x))
def initial (h : Proof Δ (Uniform.admissible m x)) : Proof Δ (valid (origin m x)) := by
  have e : Proof Δ (.eq (origin m x) (cons m (cons (.binary AuxCode.base m x)
      (cons (cons (Part.number.below m (.binary AuxCode.base m x)) .zero) .zero)))) := .refl _
  have r := Sequence.restEq e
  have b := base h
  exact .conjIntro (rewrite (Sequence.headEq r) b)
    (renameCtx (Sequence.headEq (Sequence.restEq r))
      (pairCtx ((growAll .number m _).impElim b) Elevate.nil))
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer