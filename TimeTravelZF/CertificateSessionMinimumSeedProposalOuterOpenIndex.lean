import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedFormula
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

open TreeScan.Travel (drop)
def popCtx (h : Proof Δ (canonical x)) : Proof Δ (canonical (pop x)) := by
  refine Env.onList x ?_ ?_
  · have e : Proof (.eq x .zero :: Δ) (.eq x .zero) := assumeEq
    exact renameCtx ((popMap e).eqTrans Env.popZero) Elevate.nil
  · have e := PairRange.nonempty (x := x) (Δ := nonzeroTerm x :: Δ) (.logical (.premise .zero))
    have tail := (unpairCtx (renameCtx e (PRA.under _ h))).conjRight
    exact renameCtx ((popMap e.symmEq).eqTrans (popNode _ _)) tail

def dropCtx (g i : Term n) : Proof Δ (.imp (canonical g) (canonical (drop i g))) := by
  let A := Formula.imp (canonical (rise g)) (canonical (drop (.var 0) (rise g)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,canonical,C,Evaluation.raw,AddressCode.pack,Travel.drop,Formula.instantiate,
        Formula.subst,Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (renameCtx (dropZero g) assumeEq)
    · simp only [A,canonical,C,Evaluation.raw,AddressCode.pack,Travel.drop,atSuccessor,
        Formula.subst,Term.subst_binary,Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (renameCtx (dropNext _ _)
        (popCtx (.impElim (.logical (.premise (.succ .zero))) assumeEq))))
  simpa only [A,canonical,C,Evaluation.raw,AddressCode.pack,Travel.drop,Formula.instantiate,
    Formula.subst,Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h
def atIndex {ctx : Term n} (reg : Proof Δ (canonical ctx)) (live : Proof Δ (Travel.Inputs.inRange ctx i)) :
    Proof Δ (fixed (Env.get ctx i)) :=
  (unpairCtx (renameCtx (Travel.slotCell (Travel.Inputs.available live)).symmEq
    ((dropCtx _ _).impElim reg))).conjLeft
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer