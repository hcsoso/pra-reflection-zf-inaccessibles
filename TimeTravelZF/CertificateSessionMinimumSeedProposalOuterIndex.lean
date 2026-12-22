import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterCursor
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
open MinimumFold.Pack.ContextCode (Batch Loop)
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

def offer (p e : Term n) :=
  PathCode.guard 3 (.numeral (program current)) (.binary PathCode.travel p e)
    (.numeral (program (constNat 3 1)))
def index (t e : Term n) := Term.binary PathCode.index t e
def arm (i t e : Term n) := index (stage i t) e

def zero (t e : Term n) :
    Proof Δ (.eq (arm .zero t e) (.numeral (program (.zero 3)))) := by
  let σ : Fin 1 → Term n := Fin.cases e Fin.elim0
  have h := termEq (Δ := Δ) σ (.numeral (program (.zero 3)))
  rw [numberSubst] at h
  exact (mapTwo PathCode.index (stageZero _) (.refl _)).eqTrans ((foldNil _ _ _).eqTrans h)

def next (e : Term n) (l : Proof Δ (lower (size t) (.unary .succ i))) :
    Proof Δ (.eq (arm (.unary .succ i) t e) (PathCode.either 3 (offer (item i t) e) (arm i t e))) := by
  let σ : Fin 3 → Term n := Fin.cases (item i t) (Fin.cases (arm i t e) (Fin.cases e Fin.elim0))
  have h := termEq (Δ := Δ) σ (PathCode.either 3 PathCode.offer (.var 1))
  simp only [PathCode.either,PathCode.guard,PathCode.offer,PathCode.branch,PathCode.binary,
    GateCode.threeArgs,GateCode.app,cons,Term.subst_binary,numberSubst,Term.subst] at h
  exact (mapTwo PathCode.index (stageNext l) (.refl e)).eqTrans ((foldCons _ _ _ _ _).eqTrans h)

def last (t e : Term n) :
    Proof Δ (.eq (arm (size t) t e) (index t e)) :=
  mapTwo PathCode.index (stageLast _) (.refl _)

def move (a b c : Term n) (h : Proof Δ (.eq p q)) :
    Proof Δ (.eq (miss p a b c) (miss q a b c)) :=
  Template.pairMove 3 (Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode h (.refl _)))) (.refl _)) (.refl _)

theorem subMiss (σ : Fin n → Term m) :
    (miss p q r u).subst σ = miss (p.subst σ) (q.subst σ) (r.subst σ) (u.subst σ) := by
  simp only [miss,Assembly.neg,arrow,bottom,Safe.hit,Safe.apply3,equals,appCode,cons,
    Term.subst_binary,Term.subst_one,Term.subst_zero,numberSubst,Pattern.substExpr]
  congr 1

theorem subArm (σ : Fin n → Term m) :
    (arm i t e).subst σ = arm (i.subst σ) (t.subst σ) (e.subst σ) := by
  simp only [arm,stage,index,post,size,Term.subst_binary,Term.subst_unary]
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer