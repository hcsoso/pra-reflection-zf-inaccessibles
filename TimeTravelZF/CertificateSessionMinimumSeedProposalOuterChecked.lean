import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterInduction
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

namespace Verify
open Indexed (W fetch)
open Quotation (arity payload children)
open Evaluation (raw quoted)
open SourceProgram.Checked (run ok runOk)
variable {a b c w g x y z : Term n}

namespace Grammar

def run (P : Program 2) (C : Closed P) (z : Term n) (h : Proof Δ (valid x)) :
    Proof Δ (.eq (.binary P x z) .one) := by
  refine (take P (Prefix.run _ ?_ x z)).impElim h
  intro m Γ t z v
  let H := valid t
  have r := decode (show Proof (H :: Γ) (valid t) from .logical (.premise .zero))
  let A := Formula.eq t nil
  let j := read childL t
  let k := read childR t
  let B := Formula.conj (.eq t (next j)) (.eq (read Quotation.left t) .one)
  let D := Formula.eq t (join .nodeCode j k)
  refine give P (.impIntro (Orient.split A ?_ ?_))
  · exact (mapTwo P assumeEq (.refl _)).eqTrans (C.zero _)
  · have a := (PRA.under A.neg r).impElim (.logical (.premise .zero))
    have f := PRA.under A.neg (PRA.under H v)
    refine Orient.split B ?_ ?_
    · have u : Proof (B :: A.neg :: H :: Γ) B := .logical (.premise .zero)
      exact single P C (PRA.under B f) u.conjLeft u.conjRight
    · have b := (PRA.under B.neg a).impElim (.logical (.premise .zero))
      have g := PRA.under B.neg f
      have l := b.conjRight.conjLeft
      have y := b.conjRight.conjRight
      refine Orient.split D ?_ ?_
      · exact double P C (PRA.under D g) false assumeEq (PRA.under D l) (PRA.under D y)
      · exact double P C (PRA.under D.neg g) true
          ((PRA.under D.neg b.conjLeft).impElim (.logical (.premise .zero)))
          (PRA.under D.neg l) (PRA.under D.neg y)

end Grammar

def law (x z : Term n) := Formula.imp (fresh z) (holds z x)
def test : Program 2 := Test.code (law (.var 0) (.var 1))
theorem subst (x z : Term n) :
    (law (.var 0) (.var 1)).subst (slots x z) = law x z := by
  simp only [law,holds,proof,fresh,good,data,val,SourceProgram.Checked.ok,checked,seq,symbolOk,envOk,
    fst,snd,equals,cons,SourceProgram.Checked.run,SourceProgram.Checked.args0,zeroCode,appCode,
    Evaluation.raw,SourceProgram.Checked.AllowanceRead.target,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
  rfl

def pack (h : Proof Δ (law x z)) : Proof Δ (.eq (.binary test x z) .one) := by
  rw [← subst] at h
  exact (Test.correct _ (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))).give h

def unpack (h : Proof Δ (.eq (.binary test x z) .one)) : Proof Δ (law x z) := by
  rw [← subst]
  exact (Test.correct _ (.imp (.eq _ _) (.conj (.eq _ _) (.eq _ _)))).take h

def closed : Grammar.Closed test where
  zero _ := pack (.impIntro (zero (.logical (.premise .zero))))
  one h := pack (.impIntro (one (.logical (.premise .zero))
    ((PRA.under _ (unpack h)).impElim (.logical (.premise .zero)))))
  both b h k := pack (.impIntro (both b (.logical (.premise .zero))
    ((PRA.under _ (unpack h)).impElim (.logical (.premise .zero)))
    ((PRA.under _ (unpack k)).impElim (.logical (.premise .zero)))))

def apply (ctx : Proof Δ (envOk w g)) (h : Proof Δ (Grammar.valid x)) :
    Evaluation.quoted (Δ := Δ) w g x :=
  extract ((unpack (Grammar.run test closed _ h)).impElim (start ctx))

end Verify
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer