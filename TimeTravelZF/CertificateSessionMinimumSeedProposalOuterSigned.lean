import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterSignedAtom
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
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

namespace Consistency
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open SourceProgram.Checked (tagEq pairEq taggedAt pairedAt)
open SourceProgram (literal)
open Inaccessible Inaccessible.Induction
open BodyInduction (Closed holds)
open Quote.Embed (shape embedded)
variable {x y z a b : Term n}

namespace SignedLaw
open Descent (Spec room)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
open ArityProgram (atomArity formulaArity)
open SourceProgram.Checked (atomEq sameEq lessEq negEq exEq andEq)
open SourceProgram (formP)
open Aux.Replay.Numeric.Internal.Script.Scan (needLive liveEq)
variable {w d m : Term n}
set_option maxHeartbeats 650000

def neg (h : Proof Δ (law x)) : Proof Δ (law (cons .one x)) := by
  let s := AuxCode.step
  have e : Proof Δ (.eq (raw (cons .one x)) (cons (.numeral 8) (raw x))) := by
    refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
    exact wrapAt 8 (fromTail s .one x .zero)
  exact (shift e).eqTrans ((form8 _).eqTrans ((tag 8 h).eqTrans (negEq x .zero).symmEq))

def ex (h : Proof Δ (law x)) : Proof Δ (law (cons (.numeral 3) x)) := by
  let s := AuxCode.step
  have e : Proof Δ (.eq (raw (cons (.numeral 3) x)) (cons (.numeral 11) (raw x))) := by
    refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
      (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _ ?_)))
    exact wrapAt 11 (fromTail s (.numeral 3) x .zero)
  exact (shift e).eqTrans ((form11 _).eqTrans ((tag 11 h).eqTrans (exEq x .zero).symmEq))

def both (h : Proof Δ (law x)) (k : Proof Δ (law y)) :
    Proof Δ (law (split (.numeral 2) x y)) := by
  let s := AuxCode.step
  have e : Proof Δ (.eq (raw (split (.numeral 2) x y)) (cons (.numeral 9) (pair (raw x) (raw y)))) := by
    refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
      (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
    exact wrapAt 9 (binaryComp .pairCode _ _ _ (fromLeft s (.numeral 2) x y .zero)
      (fromRight s (.numeral 2) x y .zero))
  exact (shift e).eqTrans ((form9 _ _).eqTrans
    ((tag 9 (paired h k)).eqTrans (andEq x y .zero).symmEq))

def atomRule (m d x : Term n) : forms.Case m d (cons .zero x) := by
  intro Γ _ h
  exact write (j := false) (read (j := true) ((atoms.prove atomLocal m d x).impElim
    (TupleSyntax.transfer (Bounds.atomicArity x) h)))

def negRule (m d x : Term n) : forms.Case m d (cons .one x) := by
  intro Γ h valid
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  exact write (j := false) (neg (read (j := false) (ih.impElim (TupleSyntax.transfer (Bounds.negativeArity x) valid))))

def binderRule (m d x : Term n) : forms.Case m d (cons (.numeral 3) x) := by
  intro Γ h valid
  have ih := forms.usePrior h (WidthScan.less d (rightBound _ _))
  have inner := ih.impElim (mask _ (TreeScan.bodyLive (liveEq (Bounds.existentialArity x) (unmask valid))))
  exact write (j := false) (ex (read (j := false) inner))

def formNode (m d tag x : Term n) : forms.Case m d (cons tag x) := by
  refine forms.dispatch 0 tag x (atomRule m d x) ?_
  refine forms.dispatch 1 _ x (negRule m d x) ?_
  refine forms.dispatch 2 _ x (forms.unpack 2 x (fun a b =>
    TupleSyntax.binaryRule formulaArity (.proj 0) (check false) 2 m d a b (Bounds.andArity a b)
      (fun l r => write (j := false) (both (read (j := false) l) (read (j := false) r))))) ?_
  refine forms.dispatch 3 _ x (binderRule m d x) ?_
  exact forms.impossible (zeroMask (Bounds.overflow Bounds.formRows _ x))

def formLocal : forms.Local :=
  forms.assemble (zeroMask (Bounds.nullEq Bounds.formRows)) formNode

def signed (h : Proof Δ (Uniform.admissible m x)) :
    Proof Δ (.eq (form (raw x)) (.unary SourceProgram.generator x)) := by
  have v := needLive (Bounds.initial h)
  have e := read (j := false) ((forms.prove formLocal .zero .zero x).impElim (mask _ v))
  exact e.eqTrans (SourceProgram.Checked.expand v).symmEq

end SignedLaw
end Consistency
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer