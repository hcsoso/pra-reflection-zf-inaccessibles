import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineOpenRuns
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenAssemble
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
set_option maxHeartbeats 350000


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


namespace Width
open WidthScan (valid)
variable {w : Term n}

def room (w d i : Term n) := match part with
  | .object => Term.binary .add w (.binary .sub d i)
  | _ => w
def pre (w x d t : Term n) :=
  Formula.conj (guard part (constNat 3 1) .zero x d) (.conj (TreeSyntax.ok t)
    (WidthScan.valid (Evaluation.lower t) (room part w d .zero)))
def law (w x d t i : Term n) :=
  Formula.imp (pre part w x d t) (.imp (Internal.lower d i)
    (WidthScan.valid (outcome part x d t i) (room part w d i)))

def start (w x d t : Term n) : Proof Δ (law part w x d t .zero) := by
  let Γ := Internal.lower d .zero :: pre part w x d t :: Δ
  have h : Proof Γ (pre part w x d t) := .logical (.premise (.succ .zero))
  have e := Sequence.base (Δ := Γ) Part.back (cons t (stack (CodeValidity.state part x d)))
  exact .impIntro (.impIntro (WidthScan.change (mapOne lowerCode (ContextRead.move (headEq e))).symmEq
    (.refl _) h.conjRight.conjRight))

def advance (h : Proof Δ (law part w x d t i)) : Proof Δ (law part w x d t (.unary .succ i)) := by
  let H := Internal.lower d (.unary .succ i)
  let K := pre part w x d t
  have a : Proof (H :: K :: Δ) H := assumeEq
  have b : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  have old := ((PRA.under H (PRA.under K h)).impElim b).impElim (withinPrev a)
  refine .impIntro (.impIntro (WidthScan.change (read part b.conjLeft b.conjRight.conjLeft a).symmEq (.refl _) ?_))
  cases part with
  | number => exact WidthScan.numberWitness old
  | row => exact WidthScan.unpack old
  | object =>
    exact WidthScan.witness (WidthScan.change (.refl _)
      ((mapTwo .add (.refl w) (posDiff a)).eqTrans (addSucc _ _)) old)

theorem lawQf (w x d t i : Term n) : QuantifierFree (law part w x d t i) :=
  .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.conj (.eq _ _) (.eq _ _))) (.imp (.eq _ _) (.eq _ _))
theorem lawSub (σ : Fin n → Term m) :
    (law part w x d t i).subst σ =
      law part (w.subst σ) (x.subst σ) (d.subst σ) (t.subst σ) (i.subst σ) := by
  cases part <;> simp only [law,pre,Opening.guard,focus,frame,baseOf,TupleCode.ctx,TupleCode.first,rest,CodeValidity.state,
    Part.below,TreeScan.present,R,C,Evaluation.raw,AddressCode.quoted,AddressCode.pack,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst_ternary,room,
    WidthScan.valid,WidthScan.run,WidthScan.key,WidthScan.reserve,TreeScan.Travel.plus,TreeScan.Travel.pair,
    TreeSyntax.ok,Verify.Grammar.valid,Evaluation.lower,Internal.lower,outcome,CodeValidity.reverse,
    stack,cons]

def run (w x d t i : Term n) : Proof Δ (law part w x d t i) := by
  let A := law part (rise w) (rise x) (rise d) (rise t) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (lawQf part _ _ _ _ _) ?_ ?_
    · simp only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero]
      exact start part _ _ _ _
    · simp only [A,atSuccessor,lawSub,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance part (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,lawSub,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def final (w d : Term n) := match part with
  | .object => Term.binary .add w d
  | _ => w

variable {Γ : List (Formula 2)} {w b g d t : Term 2}
def resume (mem : Proof Γ (present (C g) (R (part.below d b)))) (ok : Proof Γ (TreeSyntax.ok t))
    (child : Proof Γ (WidthScan.valid (Evaluation.lower t) (final part w d))) :
    Proof Γ (WidthScan.valid (Evaluation.lower (part.resume d b g t)) w) := by
  have e : Proof Γ (.eq (ContextRead.input d b g) (cons d (cons b (cons g .zero)))) := .refl _
  have eg := headEq (restEq (restEq e))
  have m := memTransport (Cmap eg) (Rmap (mapTwo part.action (headEq e) (headEq (restEq e)))) mem
  have init : Proof Γ (guard part (constNat 3 1) .zero (ContextRead.input d b g) d) :=
    .conjIntro (headEq e) (.conjIntro m (constantAt 1 _))
  have a : Proof Γ (.eq (final part w d) (room part w d .zero)) := by
    cases part
    · exact .refl _
    · exact mapTwo .add (.refl _) (subZero d).symmEq
    · exact .refl _
  have l : Proof Γ (.eq (room part w d d) w) := by
    cases part
    · exact .refl _
    · exact (mapTwo .add (.refl _) (diffSelf d)).eqTrans (addZero _)
    · exact .refl _
  exact WidthScan.change (.refl _) l (((run part w _ d t d).impElim
    (.conjIntro init (.conjIntro ok (WidthScan.change (.refl _) a child)))).impElim (withinSelf _))

end Width
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
