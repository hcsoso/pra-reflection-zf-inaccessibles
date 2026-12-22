import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenWrap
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

def advance (h : Proof Δ (valid (CodeValidity.state .number x i))) :
    Proof Δ (valid (CodeValidity.state .number x (.unary .succ i))) := by
  have e := Opening.down (Δ := Δ) .number x i
  have b := h.conjLeft
  exact .conjIntro (rewrite (Sequence.headEq (Sequence.restEq e)) b)
    (renameCtx (Opening.nextFrame .number x i)
      (pairCtx ((growAll .number _ _).impElim b) ((liftCtx _).impElim h.conjRight)))
def spine (x i : Term n) := Formula.imp (valid x) (valid (CodeValidity.state .number x i))
theorem spineSub {r : Nat} (σ : Fin n → Term r) :
    (spine x i).subst σ = spine (x.subst σ) (i.subst σ) := by
  simp only [spine,valid,fixed,R,Evaluation.raw,AddressCode.quoted,Opening.frame,TupleCode.ctx,
    baseOf,TupleCode.first,TupleCode.rest,canonical,C,AddressCode.pack,CodeValidity.state,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary]
def spineAll (x i : Term n) : Proof Δ (spine x i) := by
  let A := spine (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,spineSub,dropRise,Term.subst,Fin.cases_zero]
      have p : Proof (valid x :: Δ) (valid x) := .logical (.premise .zero)
      have e := Sequence.base (Δ := valid x :: Δ) Part.number.down x
      exact .impIntro (.conjIntro (rewrite (mapOne tailP (mapOne headP e)) p.conjLeft)
        (renameCtx (Opening.frameMap e) p.conjRight))
    · simp only [A,atSuccessor,spineSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (advance (i := .var 0) (x := rise x)
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,spineSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def stack (m x i : Term n) := Opening.frame (CodeValidity.state .number (origin m x) i)
def stable (i : Term n) (h : Proof Δ (Uniform.admissible m x)) : Proof Δ (canonical (stack m x i)) :=
  ((spineAll _ i).impElim (initial h)).conjRight
def numberCommutes (i : Term n) (h : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (.eq (C (AddressCode.liftN (stack m x i))) (imageOf LiftNumber.number (C (stack m x i)))) :=
  commute (stable i h)
def witness (i : Term n) (h : Proof Δ (Uniform.admissible m x)) :
    let g := Opening.contextAt .number (origin m x) m i
    Proof Δ (.eq (C (AddressCode.liftN g)) (imageOf LiftNumber.number (C g))) :=
  numberCommutes _ h

def check : Program 3 := Test.code (valid (.var (n := 3) 1))
theorem checkSub (z x d : Term n) :
    (valid (.var 1)).subst (Scan.inputs z x d) = valid x := by
  simp only [valid,fixed,R,Evaluation.raw,AddressCode.quoted,Opening.frame,TupleCode.ctx,
    baseOf,TupleCode.first,TupleCode.rest,canonical,C,AddressCode.pack,Formula.subst,
    Term.subst_binary,Term.subst_zero,Term.subst_unary,Term.subst]
  rfl
def checkOk (z : Term n) (h : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (.eq (.ternary check z (origin m x) m) .one) := by
  have e := initial h
  rw [← checkSub z _ m] at e
  exact (Test.correct _ (.conj (.eq _ _) (.eq _ _))).give e
def checked (h : Proof Δ (Opening.guard .number check z x d)) : Proof Δ (valid x) := by
  rw [← checkSub z _ d]
  exact (Test.correct _ (.conj (.eq _ _) (.eq _ _))).take h.conjRight.conjRight
def guarded (i : Term n) (h : Proof Δ (Opening.guard .number check z x d)) :
    let g := Opening.contextAt .number x d i
    Proof Δ (.eq (C (AddressCode.liftN g)) (imageOf LiftNumber.number (C g))) :=
  commute (((spineAll _ _).impElim (checked h)).conjRight)
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer