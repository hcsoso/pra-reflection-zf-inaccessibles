import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterSyntax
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

namespace TreeSyntax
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
open AddressCode (app label pair pack packCtx packStep cell unpack nil)
def binary (b : Bool) (h : Proof Δ (ok x)) (k : Proof Δ (ok y)) :
    Proof Δ (ok (AddressCode.app (gate b) x y)) :=
  Verify.Grammar.move (SourceProgram.Checked.codeEq (program (gate b)) (.equation (.proj 0 (Scan.slots x y)))
    (.equation (.proj 1 (Scan.slots x y)))) (Verify.Grammar.both b h k)

def packBase (d : Term n) : Proof Δ (ok (.binary packCtx .zero d)) :=
  Verify.Grammar.move ((foldNil (constNat 1 (program (Source.Quote.lit 0))) packStep d).eqTrans
    (constantAt _ _)) (fixedLit 0)

def packNext (x y d : Term n) (h : Proof Δ (ok (.binary packCtx y d))) :
    Proof Δ (ok (.binary packCtx (cons x y) d)) := by
  let σ := Scan.inputs x (.binary packCtx y d) d
  have e := (foldCons (Δ := Δ) (constNat 1 (program (Source.Quote.lit 0))) packStep x y d).eqTrans
    (binaryComp (AddressCode.combine .nodeCode) _ _ σ
      (unaryComp AddressCode.quote _ σ (.equation (.proj 0 σ))) (.equation (.proj 1 σ)))
  exact Verify.Grammar.move e (binary false (quote x) h)

def packOk (x : Term n) : Proof Δ (ok (pack x)) := by
  refine decode (p := packCtx) (Prefix.run _ ?_ x .zero)
  intro m Γ i t h
  apply encode
  refine casesOf (zeroCases i) ?_ ?_
  · exact Verify.Grammar.move (mapTwo packCtx assumeEq (.refl t)) (packBase t)
  · let H := Formula.eq i (.unary .succ (.unary .pred i))
    have nz : Proof (H :: Γ) (nonzeroTerm i) := liveEq (Proof.symmEq assumeEq) (.succNotZero _)
    have e := (PairRange.nonempty nz).symmEq
    have r := liveEq (mapTwo (Prefix.before (check packCtx)) e (.refl t)) (PRA.under H h)
    exact Verify.Grammar.move (mapTwo packCtx e (.refl t))
      (packNext _ _ _ (decode (Prefix.get _ r (rightBound _ _))))

def labelOk (j : Nat) (h : Proof Δ (ok x)) : Proof Δ (ok (label j x)) :=
  binary false (fixedLit j) h

def cellOk (g : Term n) (h : Proof Δ (ok x)) (k : Proof Δ (ok y)) :
    Proof Δ (ok (cell 1 x g y AddressCode.nil)) :=
  binary false (binary true (fixedLit 1)
    (binary true h (packOk g))) (binary true k (fixedLit 0))

def unpackOk (a b g : Term n) (k : Proof Δ (ok x)) : Proof Δ (ok (unpack a b g x)) :=
  cellOk _ (labelOk 3 (binary true (quote a) (quote b))) k

open OpenCode (Part)
def instruction (p : Part) (i u : Term n) : Proof Δ (ok (p.instruction i u)) := by
  cases p with
  | number => exact labelOk 8 (quote _)
  | object => exact labelOk 6 (quote _)
  | row => exact labelOk 3 (binary true (quote _) (quote _))

end TreeSyntax
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer