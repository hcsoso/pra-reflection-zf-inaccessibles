import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterForm
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeastStep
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

open Quote.Embed (branch0 branch1 branch2 branch3 branch4 translated image imageRead)
open TreeScan.Rename (embedAtom)
set_option maxHeartbeats 120000

def agrees (x : Term n) := Formula.eq (form (embedded x)) (Quote.Embed.shape x)
def test : Program 2 := Test.code (agrees (.var (n := 2) 1))
theorem sub (z x : Term n) : (agrees (.var 1)).subst (slots z x) = agrees x := by
  simp only [agrees,form,Quote.Embed.embedded,Quote.Embed.shape,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst]
  rfl

def give (z : Term n) (h : Proof Δ (agrees x)) : Proof Δ (holds test z x) := by
  rw [← sub z] at h
  exact (Test.correct _ (.eq _ _)).give h

def take (h : Proof Δ (holds test z x)) : Proof Δ (agrees x) := by
  rw [← sub z]
  exact (Test.correct _ (.eq _ _)).take h

def shift (h : Proof Δ (.eq x y)) : Proof Δ (.eq (form x) (form y)) :=
  mapTwo AddressCode.formulaP h (.refl _)

def closed : Closed test where
  eq z x y := give z ((shift (embedAtom 0 (by decide) x y)).eqTrans
    ((form0 x y).eqTrans (branch0 x y).symmEq))
  mem z x y := give z ((shift (embedAtom 1 (by decide) x y)).eqTrans
    ((form1 x y).eqTrans (branch1 x y).symmEq))
  neg h := give _ ((shift (embedNeg _)).eqTrans ((form8 _).eqTrans
    ((tag 8 (take h)).eqTrans (branch2 _).symmEq)))
  conj h k := give _ ((shift (embedJoin _ _)).eqTrans ((form9 _ _).eqTrans
    ((tag 9 (paired (take h) (take k))).eqTrans (branch3 _ _).symmEq)))
  ex h := give _ ((shift (embedExists _)).eqTrans ((form10 _).eqTrans
    ((tag 10 (take h)).eqTrans (branch4 _).symmEq)))


end Consistency
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer