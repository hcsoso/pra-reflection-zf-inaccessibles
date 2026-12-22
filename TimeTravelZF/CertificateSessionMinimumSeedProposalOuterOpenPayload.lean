import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterOpenSignedCanonical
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

open BodyInduction (Closed holds)
open Quote.Embed (embedded translated image imageRead)
open TreeScan.Rename (embedAtom substituteTemplate)
open ZF.Bisimulation (templates same_scoped)
def test : Program 2 := Test.code (fixed (embedded (.var (n := 2) 1)))
theorem sub (z x : Term n) :
    (fixed (embedded (.var 1))).subst (slots z x) = fixed (embedded x) := by
  simp only [fixed,R,Evaluation.raw,AddressCode.quoted,embedded,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rfl
def give (z : Term n) (h : Proof Δ (fixed (embedded x))) : Proof Δ (holds test z x) := by
  rw [← sub z] at h
  exact (Test.correct _ (.eq _ _)).give h
def take (h : Proof Δ (holds test z x)) : Proof Δ (fixed (embedded x)) := by
  rw [← sub z]
  exact (Test.correct _ (.eq _ _)).take h

def closed : Closed test where
  eq z x y := give z (rewrite (embedAtom 0 (by decide) x y) (Elevate.read0 _ _))
  mem z x y := give z (rewrite (embedAtom 1 (by decide) x y) (Elevate.read1 _ _))
  neg h := give _ (rewrite (embedNeg _) (neg (take h)))
  conj h k := give _ (rewrite (embedJoin _ _) (both (take h) (take k)))
  ex h := give _ (rewrite (embedExists _) (obj (take h)))

def least (x : Term n) : Proof Δ (fixed (.unary AuxCode.least x)) := by
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e := take (imageRead (Quote.Embed.Least.closed (image closed) (Δ := Δ) .zero x))
  have a := unaryComp (Source.render templates) EmbeddedCode.leastZF σ (Δ := Δ) (.refl _)
  exact rewrite (a.eqTrans (renderOpen _)) e

def matrix (h : Proof Δ (Uniform.admissible a b)) : Proof Δ (fixed (.binary AuxCode.matrix a b)) := by
  have e := take (translated closed .zero h)
  have l := unaryComp (Source.render templates) _ (slots a b) (Δ := Δ)
    (.refl (Quote.Expose.body a b))
  exact rewrite (l.eqTrans (renderOpen _)) e

def atom (x y : Term n) : Proof Δ (fixed (.unary AuxCode.same (pair x y))) := by
  let v := Term.unary (Source.atomP ZF.Bisimulation.same) (pair x y)
  have p : Proof Δ (holds test .zero v) := BodyInduction.move
    (substituteTemplate _ same_scoped x y) (Quote.Embed.fixed closed _ _ _)
  let σ : Fin 1 → Term n := Fin.cases (pair x y) Fin.elim0
  have a : Proof Δ (.eq (.unary AuxCode.same (pair x y)) (embedded v)) :=
    unaryComp TriggerKeys.embedCode _ σ (.refl _)
  exact rewrite a (take p)
def rep (i : Term n) : Proof Δ (fixed (OpenCode.Part.rep i)) :=
  rewrite (Consistency.rawRep i .zero) (obj (both (row _ (variableAt i)) (atom _ _)))

def payload (h : Proof Δ (Uniform.admissible a b)) : Proof Δ (fixed (.binary AuxCode.payload a b)) := by
  let σ := slots a b
  have l := unaryComp AuxCode.least _ σ (Proof.equation (Δ := Δ) (.proj 0 σ))
  have k := wrapAt 8 (binaryComp AuxCode.signed _ _ σ (Proof.equation (Δ := Δ) (.proj 1 σ))
    (.equation (.zero σ)))
  exact rewrite (wrapAt 9 (binaryComp .pairCode _ _ σ l
    (wrapAt 9 (binaryComp .pairCode AuxCode.matrix _ σ (.refl _) k))))
    (both (least a) (both (matrix h) (neg (Signed.signed h))))
end NumberLift
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer