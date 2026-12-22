import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteScan
import TimeTravelZF.CertificateSessionMinimumBodyClosed
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open SeedDenotation (tagEq pairEq)
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open Matrix (shape)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)

namespace Shape
open TreeScan.Travel.Inputs
def claim (z x : Term n) := Formula.imp (context z) (ready z x (code x z))
def test := Test.code (claim (.var (n := 2) 0) (.var 1))

theorem statement (z x : Term n) :
    (claim (.var 0) (.var 1)).subst (slots z x) = claim z x := by
  simp only [claim,Formula.subst,substReady,code,context,envOk,Term.subst_binary,Term.subst_unary,
    Term.subst_one,fst,snd,Term.subst]
  rfl

def read (h : Proof Δ (holds test z x)) : Proof Δ (claim z x) := by
  rw [← statement]
  exact (Test.correct (slots z x) (.imp (.eq _ _) (.eq _ _))).take h

def write (h : Proof Δ (claim z x)) : Proof Δ (holds test z x) := by
  rw [← statement] at h
  exact (Test.correct (slots z x) (.imp (.eq _ _) (.eq _ _))).give h

def use (h : Proof Δ (holds test z x)) :
    Proof (context z :: Δ) (ready z x (code x z)) :=
  (PRA.under _ (read h)).impElim (.logical (.premise .zero))

def change (e : Proof Δ (.eq (code x z) p)) (h : Proof Δ (ready z x p)) :
    Proof Δ (ready z x (code x z)) := (mapOne (course Base.proofStep) e).eqTrans h

def closed : Closed test where
  eq z x y := write (.impIntro (change (rule0 z x y)
    (run (x := x) (y := y) 0 (.conjIntro (.logical (.premise .zero)) (.logical (.premise .zero))))))
  mem z x y := write (.impIntro (change (rule1 z x y)
    (run (x := x) (y := y) 1 (.conjIntro (.logical (.premise .zero)) (.logical (.premise .zero))))))
  neg := by
    intro n Δ z x h
    exact write (.impIntro (change (rule2 z x)
      (run (x := x) (y := .zero) 2 (.conjIntro (.logical (.premise .zero)) (use h)))))
  conj := by
    intro n Δ z x y h t
    exact write (.impIntro (change (rule3 z x y)
      (run (x := x) (y := y) 3 (.conjIntro (.logical (.premise .zero)) (.conjIntro (use h) (use t))))))
  ex := by
    intro n Δ z x h
    exact write (.impIntro (change (rule4 z x)
      (run (x := x) (y := .zero) 4 (.conjIntro (.logical (.premise .zero)) (use h)))))

def quoted (ctx : Proof Δ (envOk w g)) (h : Proof Δ (holds test (pair w g) x)) :
    Link Δ w g (shape x) (target x) := by
  have l := pairFields.left (Γ := Δ) w g
  have r := pairFields.right (Γ := Δ) w g
  have u := (read h).impElim ((mapTwo Context.valid r l).eqTrans ctx)
  exact ⟨Matrix.valid _ _,numeralOk _ _,_,
    u.eqTrans (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _)))⟩

end Shape
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote