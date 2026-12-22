import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenPage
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

def outcome (x d t i : Term n) := Evaluation.lower (TupleCode.first (CodeValidity.reverse part x d t i))
def read (h : Proof Δ (guard part Q z x d))
    (ok : Proof Δ (TreeSyntax.ok t)) (lt : Proof Δ (Internal.lower d (.unary .succ i))) :
    Proof Δ (.eq (outcome part x d t (.unary .succ i))
      (node part i (baseOf x) (contextAt part x d i) (outcome part x d t i))) := by
  let j := index d i
  let y := CodeValidity.reverse part x d t i
  have info := locate part h lt
  have past := ((TreeSyntax.runAt part x d t i).impElim ok).impElim (withinPrev lt)
  have a := past.conjLeft.eqTrans ((mapOne headP (mapOne headP (mapOne headP
    (mapTwo (TupleCode.run part.down) (posDiff lt) (.refl _))))).eqTrans (saved part x j))
  have e := (Sequence.next (Δ := Δ) Part.back i (cons t (stack (CodeValidity.state part x d)))).eqTrans
    (backEq _)
  have op := (headEq (headEq a)).eqTrans info.op
  have g := mapTwo AddressCode.packCtx (restEq (headEq a)) (.refl .zero)
  have k := mapTwo (AddressCode.combine .pairCode) op g
  have entry : Proof Δ (.eq (TupleCode.first (CodeValidity.reverse part x d t (.unary .succ i)))
      (assemble part i (baseOf x) (contextAt part x d i) (TupleCode.first y))) :=
    (headEq e).eqTrans (mapTwo (AddressCode.combine .nodeCode)
      (mapTwo (AddressCode.combine .pairCode) (.refl _) k) (.refl _))
  exact (mapOne lowerCode (ContextRead.move entry)).eqTrans (Opening.nodeEq part _ _ _ _)

def back (S : Supports part P Q) (h : Proof Δ (guard part Q z x d))
    (ok : Proof Δ (TreeSyntax.ok t)) (lt : Proof Δ (Internal.lower d (.unary .succ i)))
    (child : Proof Δ (good P z (now part x d i) (outcome part x d t i))) :
    Proof Δ (good P z (now part x d (.unary .succ i)) (outcome part x d t (.unary .succ i))) := by
  have info := locate part h lt
  exact Opening.trans (.refl _) (read part h ok lt)
    (step part S h lt info.mem (Opening.trans info.child.symmEq (.refl _) child))

def pre (P : Program 2) (Q : Program 3) (z x d t : Term n) :=
  Formula.conj (guard part Q z x d) (.conj (TreeSyntax.ok t)
    (good P z (frame (CodeValidity.state part x d)) (Evaluation.lower t)))
def law (P : Program 2) (Q : Program 3) (z x d t i : Term n) :=
  Formula.imp (pre part P Q z x d t) (.imp (Internal.lower d i)
    (good P z (now part x d i) (outcome part x d t i)))
def start (P : Program 2) (Q : Program 3) (z x d t : Term n) :
    Proof Δ (law part P Q z x d t .zero) := by
  let Γ := Internal.lower d .zero :: pre part P Q z x d t :: Δ
  have h : Proof Γ (pre part P Q z x d t) := .logical (.premise (.succ .zero))
  have e := Sequence.base (Δ := Γ) Part.back (cons t (stack (CodeValidity.state part x d)))
  have g := frameMap (mapTwo (TupleCode.run part.down) (subZero (Δ := Γ) d) (.refl x))
  exact .impIntro (.impIntro (Opening.trans g (mapOne lowerCode (ContextRead.move (headEq e)))
    h.conjRight.conjRight))
def advance (S : Supports part P Q) (h : Proof Δ (law part P Q z x d t i)) :
    Proof Δ (law part P Q z x d t (.unary .succ i)) := by
  let H := Internal.lower d (.unary .succ i)
  let K := pre part P Q z x d t
  have a : Proof (H :: K :: Δ) H := assumeEq
  have b : Proof (H :: K :: Δ) K := .logical (.premise (.succ .zero))
  have old := ((PRA.under H (PRA.under K h)).impElim b).impElim (withinPrev a)
  exact .impIntro (.impIntro (back part S b.conjLeft b.conjRight.conjLeft a old))
end Opening
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer