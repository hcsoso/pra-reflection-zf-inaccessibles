import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteRaw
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
open Script.Counter (specializeAt countNil countNode nilTuple snocTuple block)
open RootCut (four)
open TupleCode (blocks layer)
open SeedInput
variable {i : Term n}
open TreeScan
open Script.Scan (passLive needLive)
open Script.Counter (omegaCode wrapEq)
open Inaccessible

namespace Expose
open Transfer
theorem shapeSub (σ : Fin n → Term m) (A : ZF.Formula) :
    (Rename.shapeTerm 0 Term.numeral A).subst σ = Rename.shapeTerm 0 Term.numeral A := by
  induction A <;> simp only [Rename.shapeTerm,MatrixCode.slots,tagTerm,joinCode,
    Term.subst_binary,Pattern.substNum, *]

def renderMove {σ : Fin m → Term n} {τ : Fin r → Term n} {a : Term m} {b : Term r}
    (h : Proof Δ (.eq (Pattern.expr σ a) (Pattern.expr τ b))) :
    Proof Δ (.eq (Pattern.expr σ (rendered a)) (Pattern.expr τ (rendered b))) := by
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode h (.refl _))))

def blockMove {σ : Fin m → Term n} {τ : Fin r → Term n} {a b : Term m} {c d : Term r}
    (l : Proof Δ (.eq (Pattern.expr σ a) (Pattern.expr τ c)))
    (r : Proof Δ (.eq (Pattern.expr σ b) (Pattern.expr τ d))) :
    Proof Δ (.eq (Pattern.expr σ (block a b)) (Pattern.expr τ (block c d))) := by
  have h : ∀ j, Proof Δ (.eq (slots (Pattern.expr σ a) (Pattern.expr σ b) j)
      (slots (Pattern.expr τ c) (Pattern.expr τ d) j)) :=
    Fin.cases l (Fin.cases r (fun j => Fin.elim0 j))
  exact Fold.trans h (block (.var 0) (.var 1))

def matrix := Matrix.shape (body (.var (n := 2) 0) (.var 1))
def assignment := vec (.var 0) (.var 1) matrix

def tail : Proof hypotheses (.eq (Fold.run (.var 0) matrix) TupleCode.args) := by
  let σ := slots (.var (n := 2) 0) (.var 1)
  have e := binaryComp MatrixCode.shape (ArithmeticTranslation.bodyAt valuePair) _ σ (Δ := hypotheses) (.refl _) (.equation (.zero σ))
  exact (binaryComp blocks (.proj 0) MatrixCode.body σ (.equation (.proj 0 σ)) e).symmEq

def shapeEq (σ : Fin m → Term 2) (B : ZF.Formula) :
    Proof hypotheses (.eq (Pattern.expr σ (Rename.shapeTerm 0 Term.numeral B))
      (.numeral (MatrixCode.S B.code))) := by
  let τ : Fin 0 → Term m := Fin.elim0
  let v := fun j : Fin 0 => cons (.zero (n := 2)) (.numeral j.val)
  have e := plugged σ τ (Rename.shapeTerm 0 Term.numeral B)
  rw [shapeSub] at e
  have h : (fun j => Pattern.expr σ (τ j)) = v := by funext j; exact Fin.elim0 j
  rw [e,h,MatrixCode.shapeEq 0]
  exact (AnswerCode.exprEq _).symmEq

def omega (σ : Fin m → Term 2) :
    Proof hypotheses (.eq (Pattern.expr σ omegaCode) TupleCode.omega) :=
  shapeEq σ (ZF.Omega.leastInductive 0)

end Expose
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote