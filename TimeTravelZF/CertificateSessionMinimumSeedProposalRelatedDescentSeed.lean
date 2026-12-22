import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCollected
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

namespace Seed
open Opening (baseOf C R)
variable (stage : Part)
def advance (h : Proof Δ (NumberLift.valid (CodeValidity.state stage x i))) :
    Proof Δ (NumberLift.valid (CodeValidity.state stage x (.unary .succ i))) := by
  have e := Opening.down (Δ := Δ) stage x i
  have b := h.conjLeft
  refine .conjIntro (NumberLift.rewrite (Sequence.headEq (Sequence.restEq e)) b)
    (renameCtx (Opening.nextFrame stage x i) ?_)
  have u := (NumberLift.growAll (Δ := Δ) stage (Opening.remaining (CodeValidity.state stage x i)) _).impElim b
  cases stage with
  | number => exact pairCtx u ((NumberLift.liftCtx _).impElim h.conjRight)
  | object => exact pairCtx u ((Object.liftCtx _).impElim h.conjRight)
  | row => exact pairCtx (NumberLift.rep _) (pairCtx u h.conjRight)
def spine (x i : Term n) := Formula.imp (NumberLift.valid x) (NumberLift.valid (CodeValidity.state stage x i))
theorem spineSub {r : Nat} (σ : Fin n → Term r) :
    (spine stage x i).subst σ = spine stage (x.subst σ) (i.subst σ) := by
  simp only [spine,NumberLift.valid,NumberLift.fixed,R,Evaluation.raw,AddressCode.quoted,Opening.frame,TupleCode.ctx,
    baseOf,TupleCode.first,TupleCode.rest,canonical,C,AddressCode.pack,CodeValidity.state,
    Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_unary]
def spineAll (x i : Term n) : Proof Δ (spine stage x i) := by
  let A := spine stage (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.conj (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,spineSub,dropRise,Term.subst,Fin.cases_zero]
      have p : Proof (NumberLift.valid x :: Δ) (NumberLift.valid x) := .logical (.premise .zero)
      have e := Sequence.base (Δ := NumberLift.valid x :: Δ) stage.down x
      exact .impIntro (.conjIntro (NumberLift.rewrite (mapOne tailP (mapOne headP e)) p.conjLeft)
        (renameCtx (Opening.frameMap e) p.conjRight))
    · simp only [A,atSuccessor,spineSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (advance stage (i := .var 0) (x := rise x)
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,spineSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h


def input (d x g : Term n) :
    Proof Δ (.eq (ContextRead.input d x g) (cons d (cons x (cons g .zero)))) := .refl _

def saved {d x g : Term 2} (b : Proof Γ (NumberLift.fixed x)) (h : Proof Γ (canonical g)) :
    Proof Γ (canonical (Opening.frame (stage.saved d x g))) := by
  have e := input (Δ := Γ) d x g
  exact ((spineAll stage (ContextRead.input d x g) d).impElim
    (.conjIntro (NumberLift.rewrite (headEq (restEq e)) b)
      (renameCtx (headEq (restEq (restEq e))) h))).conjRight

def context (h : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (canonical OpenCode.rowsCtx) :=
  saved .row (NumberLift.payload h)
    (saved .object (NumberLift.core h) (NumberLift.stable (.var 0) h))

def represented : Proof Γ (rows (.var 0) OpenCode.rowsCtx) := by
  let d := Term.var (n := 2) 0
  have e := input (Δ := Γ) d OpenCode.payloadTerm OpenCode.objectsCtx
  have a := headEq (restEq (restEq e))
  have b := headEq (restEq e)
  have c := headEq e
  exact gathered (.conjIntro c (.conjIntro (memTransport (Opening.Cmap a)
    (Opening.Rmap (mapTwo Part.row.action c b)) Opening.groups) (Opening.alwaysOk _ _ _)))

def seedData (h : Proof Γ (Uniform.admissible (.var 0) (.var 1))) :
    Proof Γ (data Descend.seed) := by
  have a := NumberLift.least (Δ := Γ) (.var 0)
  have b := NumberLift.matrix h
  have c := NumberLift.neg (NumberLift.Signed.signed h)
  have d := NumberLift.both b c
  have r : Proof Γ (parameters (.var 0) OpenCode.middle) :=
    .conjIntro (pairCtx a (pairCtx d (context h))) (.conjIntro (presentHead _ _)
      (prependRows _ (prependRows _ represented)))
  have q := prepend _ b (prepend _ c r)
  have e : Proof Γ (.eq Descend.seed (cons (.var 1) (cons .zero (cons (.var 0) OpenCode.context)))) :=
    .refl _
  have f := headEq (restEq e)
  have g := headEq (restEq (restEq e))
  have i := headEq e
  have l := (Driver.chooseZero f (.binary AuxCode.matrix (widthAt Descend.seed) (TupleCode.first Descend.seed))
    (.binary AuxCode.signed (TupleCode.first Descend.seed) .zero)).eqTrans (mapTwo AuxCode.matrix g i)
  have t := Driver.chooseZero f .one .zero
  have v := liveEq t.symmEq (Proof.succNotZero .zero)
  exact dataMap i g (restEq (restEq (restEq e))) l
    ((Driver.chooseLive v _ _).eqTrans (mapTwo AuxCode.signed i (.refl _)))
    (.conjIntro h (.conjIntro q (.conjIntro (presentHead _ _) (presentTail _ (presentHead _ _)))))
end Seed
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer