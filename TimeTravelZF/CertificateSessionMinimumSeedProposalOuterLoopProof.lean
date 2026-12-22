import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterSigned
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

open TreeSyntax (iterate)
def next (s : Program 2) := s.apply₂ (.proj 0 : Program 3) (.proj 1)
def run (s : Program 3) := Program.recNat (.proj 0 : Program 1) s
def Respects (s t : Program 3) :=
  ∀ {m : Nat} {Γ : List (Formula m)} (i a b x y : Term m), Proof Γ (.eq (form x) y) →
    Proof Γ (.eq (form (.app s (Scan.inputs i x a))) (.app t (Scan.inputs i y b)))
variable {s t : Program 3}
def loopNext (h : Respects s t) (i a b : Term n)
    (r : Proof Δ (.eq (form (.binary (run s) i a)) (.binary (run t) i b))) :
    Proof Δ (.eq (form (.binary (run s) (.unary .succ i) a)) (.binary (run t) (.unary .succ i) b)) :=
  (shift (recStep i a (.proj 0) s)).eqTrans ((h i a b _ _ r).eqTrans (recStep i b (.proj 0) t).symmEq)

def loop (h : Respects s t) (i : Term n) (init : Proof Δ (.eq (form a) b)) :
    Proof Δ (.eq (form (.binary (run s) i a)) (.binary (run t) i b)) := by
  let A := Formula.imp (.eq (form (rise a)) (rise b))
    (.eq (form (.binary (run s) (.var 0) (rise a))) (.binary (run t) (.var 0) (rise b)))
  have q : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,form,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((shift ((recBase a (.proj 0) s).eqTrans
        (.equation (.proj 0 _)))).eqTrans ((Proof.logical (.premise .zero)).eqTrans
          ((recBase b (.proj 0) t).eqTrans (.equation (.proj 0 _))).symmEq))
    · simp only [A,form,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (loopNext h (.var 0) (rise a) (rise b)
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  have v := Proof.allElim i q
  simp only [A,form,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] at v
  exact v.impElim init

set_option maxHeartbeats 45000
def closeRule (j : Nat) (eq : ∀ {m : Nat} {Γ : List (Formula m)} (x : Term m),
    Proof Γ (.eq (form (cons (.numeral j) x)) (taggedAt j (form x)))) :
    Respects (nodeCode.apply₂ (constNat 3 j) (.proj 1))
      (next (SourceProgram.tagged j (.proj 1))) := by
  intro m Γ i a b x y h
  let σ := Scan.inputs i y b
  have e := (binaryComp (SourceProgram.tagged j (.proj 1)) _ _ σ (.equation (.proj 0 σ))
    (.equation (.proj 1 σ)) (Δ := Γ)).eqTrans (tagEq j (.equation (.proj 1 _)))
  exact (shift (pairAt (constantAt j (Scan.inputs i x a)) (.equation (.proj 1 _)))).eqTrans
    ((eq _).eqTrans ((tag j h).eqTrans e.symmEq))
end Consistency
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer