import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBudgetLaw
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


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)
open Sequence (headEq restEq)

open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

namespace Budget
open Inaccessible.Induction Inaccessible.Induction.Provenance Restart.Cutoff.Guarded
open Dynamic.Session.PhysicalLaunch.NumberSite.Fabric.Step.Total (Spec)
open BodyInduction (formStep entry difference appTag appPair)
open BodyInduction.Read (args payload allowance top read)
open Translation (split)
variable {m : Term n}

def raw (d x : Term n) := Term.binary (ArithmeticTranslation.bodyAt valuePair) d x
def initial (d x : Term n) :
    Proof Δ (.eq (raw d x) (run (.binary .add x d) d x)) := by
  let ρ := slots d x
  have e : Proof Δ (.eq (.app (.proj 1) ρ) x) := .equation (.proj 1 ρ)
  have t : Proof Δ (.eq (.app (.proj 0) ρ) d) := .equation (.proj 0 ρ)
  exact binaryComp (paramCourse formStep) _ _ ρ
    (binaryComp .pairCode _ _ ρ e (e.eqTrans (cancelAdd x d).symmEq)) (binaryComp .add _ _ ρ e t)

def atWidth (ok : Proof Δ (Uniform.admissible d x)) (h : Proof Δ (room b d x)) :
    Proof Δ (.eq (run b d x) (raw d x)) :=
  (compare (needLive (Bounds.initial ok)) h (plainRoom (withinSelf x) d)).eqTrans (initial d x).symmEq

def atomicAt (d x : Term n) :
    Proof Δ (.eq (raw d (cons .zero x)) (.unary (ArithmeticTranslation.atomProgram valuePair) x)) :=
  (initial _ _).eqTrans (atomic _ _ _)

def negAt (ok : Proof Δ (Uniform.admissible d x)) :
    Proof Δ (.eq (raw d (cons .one x)) (cons (.numeral 2) (raw d x))) := by
  have h := plainRoom (withinSelf (Δ := Δ) (cons .one x)) d
  exact (initial _ _).eqTrans ((neg h).eqTrans
    (mapTwo .nodeCode (.refl _) (atWidth ok (small h (rightBound _ _)))))

def bothAt (l : Proof Δ (Uniform.admissible d x)) (r : Proof Δ (Uniform.admissible d y)) :
    Proof Δ (.eq (raw d (split (.numeral 2) x y))
      (split (.numeral 3) (raw d x) (raw d y))) := by
  have h := plainRoom (withinSelf (Δ := Δ) (split (.numeral 2) x y)) d
  exact (initial _ _).eqTrans ((conj h).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
      (atWidth l (small h (Translation.lhsLt _ _ _)))
      (atWidth r (small h (Translation.rhsLt _ _ _))))))

def existsAt (ok : Proof Δ (Uniform.admissible (.unary .succ d) x)) :
    Proof Δ (.eq (raw d (cons (.numeral 3) x))
      (cons (.numeral 4) (split (.numeral 3) (scope d) (raw (.unary .succ d) x)))) := by
  have h := plainRoom (withinSelf (Δ := Δ) (cons (.numeral 3) x)) d
  exact (initial _ _).eqTrans ((bind h).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (.refl _) (atWidth ok (deeper h (rightBound _ _)))))))
end Budget
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer