import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterBad
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedLink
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

def form (x : Term n) := Term.binary AddressCode.formulaP x .zero
def num (x : Term n) := Term.binary SourceProgram.termP x .zero
def expand (x : Term n) : Proof Δ (.eq (AddressCode.quoted x) (form x)) :=
  binaryComp AddressCode.formulaP (.proj 0) (.zero 1) (Fin.cases x Fin.elim0)
    (.equation (.proj 0 _)) (.equation (.zero _))
def paired (e : Proof Δ (.eq x a)) (f : Proof Δ (.eq y b)) :
    Proof Δ (.eq (pairedAt x y) (pairedAt a b)) := Safe.Bundle.mapBinary _ e f
def tag (j : Nat) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (taggedAt j x) (taggedAt j y)) := Safe.Bundle.mapBinary _ (.refl _) e

def form0 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 0) (pair x y))) (taggedAt 0 (pairedAt (.unary literal x) (.unary literal y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchHit _ 0 ?_)
  exact tagEq 0 (pairEq (unaryComp literal _ _ (Translation.leftAt s (.numeral 0) x y .zero)) (unaryComp literal _ _ (Translation.rightAt s (.numeral 0) x y .zero)))

def form1 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 1) (pair x y))) (taggedAt 1 (pairedAt (.unary literal x) (.unary literal y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact tagEq 1 (pairEq (unaryComp literal _ _ (Translation.leftAt s (.numeral 1) x y .zero)) (unaryComp literal _ _ (Translation.rightAt s (.numeral 1) x y .zero)))

def form5 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 5) (pair x y))) (taggedAt 5 (pairedAt (num x) (.unary literal y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 5) (by decide) _ (branchSkip (i := 1) (j := 5) (by decide) _ (branchSkip (i := 2) (j := 5) (by decide) _ (branchSkip (i := 3) (j := 5) (by decide) _ (branchSkip (i := 4) (j := 5) (by decide) _ (branchHit _ 5 ?_))))))
  exact tagEq 5 (pairEq (binaryComp SourceProgram.termP _ _ _ (Translation.leftAt s (.numeral 5) x y .zero) (depthAt _ _ _)) (unaryComp literal _ _ (Translation.rightAt s (.numeral 5) x y .zero)))

def form6 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 6) (pair x y))) (taggedAt 6 (pairedAt (num x) (num y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 6) (by decide) _ (branchSkip (i := 1) (j := 6) (by decide) _ (branchSkip (i := 2) (j := 6) (by decide) _ (branchSkip (i := 3) (j := 6) (by decide) _ (branchSkip (i := 4) (j := 6) (by decide) _ (branchSkip (i := 5) (j := 6) (by decide) _ (branchHit _ 6 ?_)))))))
  exact tagEq 6 (pairEq (binaryComp SourceProgram.termP _ _ _ (Translation.leftAt s (.numeral 6) x y .zero) (depthAt _ _ _)) (binaryComp SourceProgram.termP _ _ _ (Translation.rightAt s (.numeral 6) x y .zero) (depthAt _ _ _)))

def form7 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 7) (pair x y))) (taggedAt 7 (pairedAt (num x) (num y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 7) (by decide) _ (branchSkip (i := 1) (j := 7) (by decide) _ (branchSkip (i := 2) (j := 7) (by decide) _ (branchSkip (i := 3) (j := 7) (by decide) _ (branchSkip (i := 4) (j := 7) (by decide) _ (branchSkip (i := 5) (j := 7) (by decide) _ (branchSkip (i := 6) (j := 7) (by decide) _ (branchHit _ 7 ?_))))))))
  exact tagEq 7 (pairEq (binaryComp SourceProgram.termP _ _ _ (Translation.leftAt s (.numeral 7) x y .zero) (depthAt _ _ _)) (binaryComp SourceProgram.termP _ _ _ (Translation.rightAt s (.numeral 7) x y .zero) (depthAt _ _ _)))

def form8 (x : Term n) :
    Proof Δ (.eq (form (cons (.numeral 8) x)) (taggedAt 8 (form x))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 8) (by decide) _ (branchSkip (i := 1) (j := 8) (by decide) _ (branchSkip (i := 2) (j := 8) (by decide) _ (branchSkip (i := 3) (j := 8) (by decide) _ (branchSkip (i := 4) (j := 8) (by decide) _ (branchSkip (i := 5) (j := 8) (by decide) _ (branchSkip (i := 6) (j := 8) (by decide) _ (branchSkip (i := 7) (j := 8) (by decide) _ (branchHit _ 8 ?_)))))))))
  exact tagEq 8 (fromTail s (.numeral 8) x .zero)

def form9 (x y : Term n) :
    Proof Δ (.eq (form (cons (.numeral 9) (pair x y))) (taggedAt 9 (pairedAt (form x) (form y)))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 9) (by decide) _ (branchSkip (i := 1) (j := 9) (by decide) _ (branchSkip (i := 2) (j := 9) (by decide) _ (branchSkip (i := 3) (j := 9) (by decide) _ (branchSkip (i := 4) (j := 9) (by decide) _ (branchSkip (i := 5) (j := 9) (by decide) _ (branchSkip (i := 6) (j := 9) (by decide) _ (branchSkip (i := 7) (j := 9) (by decide) _ (branchSkip (i := 8) (j := 9) (by decide) _ (branchHit _ 9 ?_))))))))))
  exact tagEq 9 (pairEq (fromLeft s (.numeral 9) x y .zero) (fromRight s (.numeral 9) x y .zero))

def form10 (x : Term n) :
    Proof Δ (.eq (form (cons (.numeral 10) x)) (taggedAt 10 (form x))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 10) (by decide) _ (branchSkip (i := 1) (j := 10) (by decide) _ (branchSkip (i := 2) (j := 10) (by decide) _ (branchSkip (i := 3) (j := 10) (by decide) _ (branchSkip (i := 4) (j := 10) (by decide) _ (branchSkip (i := 5) (j := 10) (by decide) _ (branchSkip (i := 6) (j := 10) (by decide) _ (branchSkip (i := 7) (j := 10) (by decide) _ (branchSkip (i := 8) (j := 10) (by decide) _ (branchSkip (i := 9) (j := 10) (by decide) _ (branchHit _ 10 ?_)))))))))))
  exact tagEq 10 (fromTail s (.numeral 10) x .zero)

def form11 (x : Term n) :
    Proof Δ (.eq (form (cons (.numeral 11) x)) (taggedAt 11 (form x))) := by
  let s := AddressCode.step
  refine (unfoldAt s _ _).eqTrans (branchSkip (i := 0) (j := 11) (by decide) _ (branchSkip (i := 1) (j := 11) (by decide) _ (branchSkip (i := 2) (j := 11) (by decide) _ (branchSkip (i := 3) (j := 11) (by decide) _ (branchSkip (i := 4) (j := 11) (by decide) _ (branchSkip (i := 5) (j := 11) (by decide) _ (branchSkip (i := 6) (j := 11) (by decide) _ (branchSkip (i := 7) (j := 11) (by decide) _ (branchSkip (i := 8) (j := 11) (by decide) _ (branchSkip (i := 9) (j := 11) (by decide) _ (branchSkip (i := 10) (j := 11) (by decide) _ (?_))))))))))))
  exact tagEq 11 (fromTail s (.numeral 11) x .zero)

end Consistency
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer