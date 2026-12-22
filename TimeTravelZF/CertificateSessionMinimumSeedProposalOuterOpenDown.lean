import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenQuote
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
def baseOf (x : Term n) := TupleCode.first (rest x)
def remaining (x : Term n) := Term.unary .pred (TupleCode.first x)
def frame (x : Term n) := TupleCode.ctx x
def turn (x : Term n) := part.push (remaining x) (baseOf x) (frame x)
def focus (x : Term n) := present (C (frame x)) (R (part.below (TupleCode.first x) (baseOf x)))
def frameMap (h : Proof Δ (.eq x y)) : Proof Δ (.eq (frame x) (frame y)) :=
  mapOne tailP (mapOne headP (mapOne headP h))
def focusMap (e : Proof Δ (.eq x y)) (h : Proof Δ (focus part y)) :
    Proof Δ (focus part x) :=
  memTransport (Cmap (frameMap e)) (Rmap (mapTwo part.action (mapOne tailP e)
    (mapOne tailP (mapOne headP e)))) h

def ready (i b g : Term n) :
    Proof Δ (present (C (part.push i b g)) (R (part.below i b))) := by
  cases part with
  | number => exact memTransport (Opening.push _ _) (.refl _) (presentHead _ _)
  | object => exact memTransport (Opening.push _ _) (.refl _) (presentHead _ _)
  | row => exact memTransport ((Opening.push _ _).eqTrans (mapTwo .nodeCode (.refl _)
      (Opening.push _ _))) (.refl _) (presentTail _ (presentHead _ _))

def down (x i : Term n) :
    Proof Δ (.eq (CodeValidity.state part x (.unary .succ i))
      (part.descend (CodeValidity.state part x i))) :=
  (Sequence.next part.down i x).eqTrans (CodeValidity.downEq part _)
def nextFrame (x i : Term n) :
    Proof Δ (.eq (frame (CodeValidity.state part x (.unary .succ i)))
      (turn part (CodeValidity.state part x i))) :=
  headEq (restEq (restEq (down part x i)))

def facts (x i : Term n) :=
  let y := CodeValidity.state part x i
  Formula.conj (.eq (TupleCode.first y) (.binary .sub (TupleCode.first x) i))
    (.conj (.eq (baseOf y) (baseOf x)) (focus part y))
def factsNext (h : Proof Δ (facts part x i)) : Proof Δ (facts part x (.unary .succ i)) := by
  have a := down (Δ := Δ) part x i
  have k := headEq a
  have l := headEq (restEq a)
  exact .conjIntro (k.eqTrans ((mapOne .pred h.conjLeft).eqTrans (Internal.subSucc _ _).symmEq))
    (.conjIntro (l.eqTrans h.conjRight.conjLeft)
      (memTransport (Cmap (nextFrame part x i)) (Rmap (mapTwo part.action k l))
        (ready part _ _ _)))

def seed (x i : Term n) := Formula.imp (focus part x) (facts part x i)
theorem seedSub (σ : Fin n → Term m) :
    (seed part x i).subst σ = seed part (x.subst σ) (i.subst σ) := by
  simp only [seed,focus,facts,frame,baseOf,TupleCode.ctx,TupleCode.first,rest,CodeValidity.state,
    Part.below,TreeScan.present,R,C,Evaluation.raw,AddressCode.quoted,AddressCode.pack,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one]
def seedAll (x i : Term n) : Proof Δ (seed part x i) := by
  let A := seed part (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))) ?_ ?_
    · simp only [A,Formula.instantiate,seedSub,dropRise,Term.subst,Fin.cases_zero]
      have e := Sequence.base (Δ := focus part x :: Δ) part.down x
      exact .impIntro (.conjIntro ((mapOne tailP e).eqTrans (subZero _).symmEq)
        (.conjIntro (mapOne tailP (mapOne headP e))
          (focusMap part e (.logical (.premise .zero)))))
    · simp only [A,atSuccessor,seedSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (factsNext part
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  simpa only [A,Formula.instantiate,seedSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer