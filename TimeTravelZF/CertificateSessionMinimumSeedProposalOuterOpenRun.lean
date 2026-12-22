import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenBack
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

theorem goodQf (P : Program 2) (z g t : Term n) : QuantifierFree (good P z g t) :=
  .conj (.imp (.eq _ _) .falsum) (.conj (.eq _ _) (.eq _ _))
theorem lawQf (P : Program 2) (Q : Program 3) (z x d t i : Term n) :
    QuantifierFree (law part P Q z x d t i) :=
  .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.conj (.eq _ _) (goodQf _ _ _ _))) (.imp (.eq _ _) (goodQf _ _ _ _))
theorem lawSub (σ : Fin n → Term m) :
    (law part P Q z x d t i).subst σ =
      law part P Q (z.subst σ) (x.subst σ) (d.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [law,pre,guard,focus,frame,baseOf,TupleCode.ctx,TupleCode.first,rest,CodeValidity.state,
    Part.below,TreeScan.present,R,C,Evaluation.raw,AddressCode.quoted,AddressCode.pack,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst_ternary,
    good,nonzeroTerm,Formula.neg,TreeScan.ctx,TreeScan.fields,Script.Scan.hd,Route.holds,
    TreeSyntax.ok,Verify.Grammar.valid,Evaluation.lower,Internal.lower,now,outcome,CodeValidity.reverse,
    stack,cons]

def run (S : Supports part P Q) (z x d t i : Term n) : Proof Δ (law part P Q z x d t i) := by
  let A := law part P Q (rise z) (rise x) (rise d) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (lawQf part _ _ _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact start part _ _ _ _ _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance part S (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def finish (S : Supports part P Q) (h : Proof Δ (guard part Q z x d))
    (ok : Proof Δ (TreeSyntax.ok t))
    (child : Proof Δ (good P z (frame (CodeValidity.state part x d)) (Evaluation.lower t))) :
    Proof Δ (good P z (frame x) (outcome part x d t d)) := by
  have e := (mapTwo (TupleCode.run part.down) (diffSelf (Δ := Δ) d) (.refl x)).eqTrans
    (Sequence.base part.down x)
  exact Opening.trans (frameMap e.symmEq) (.refl _)
    (((run part S z x d t d).impElim (.conjIntro h (.conjIntro ok child))).impElim (withinSelf _))

variable {Γ : List (Formula 2)} {z b g d t : Term 2}
def resume (S : Supports part P Q)
    (init : Proof Γ (.eq (.ternary Q z (ContextRead.input d b g) d) .one))
    (mem : Proof Γ (present (C g) (R (part.below d b))))
    (ok : Proof Γ (TreeSyntax.ok t))
    (child : Proof Γ (good P z (frame (part.saved d b g)) (Evaluation.lower t))) :
    Proof Γ (good P z g (Evaluation.lower (part.resume d b g t))) := by
  have e : Proof Γ (.eq (ContextRead.input d b g) (cons d (cons b (cons g .zero)))) := .refl _
  have eg := headEq (restEq (restEq e))
  have m := memTransport (Cmap eg) (Rmap (mapTwo part.action (headEq e) (headEq (restEq e)))) mem
  exact Opening.trans eg.symmEq (.refl _)
    (finish part S (.conjIntro (headEq e) (.conjIntro m init)) ok child)
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer