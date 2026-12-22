import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterGuard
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
variable {u : Term 2}
def recognized (h : Proof Δ (ok e)) : Proof Δ (symbolOk (.numeral 2) e) := by
  have l := Verify.Grammar.run Verify.test Verify.closed (pair .zero .zero) h
  exact ((Verify.unpack l).impElim (Verify.start (nilEnv _))).conjLeft

def closed (u : Term 2) : Proof Γ (ok (address (guard u))) := by
  have a := assemble (guarded (Δ := Γ) u)
  exact Verify.Grammar.move (RootCode.yes _ _ (recognized a)) a

def checked (u : Term 2) : Proof Γ (symbolOk (.numeral 2) (guard u)) :=
  recognized (guarded _)

def addressAt (u : Term 2) := (address (guard u)).subst (Input.small X)
def treeAt (u : Term 2) := Evaluation.lower (addressAt u)

def acceptsAt (u : Term 2) : Proof Γ (ok (addressAt u)) := by
  have h := PRA.Specialize.closed (Δ := Γ) (Input.small X) (closed (Γ := []) u)
  simp only [ok,Verify.Grammar.valid,Formula.subst,Term.subst_binary,Term.subst_one,Term.subst_zero] at h
  exact h

def source (B : Layout) (fit : B.Fits) (u : Term 2)
    (eq : B.rootAt X = PathCode.start (addressAt u)) : B.Source (treeAt u) := by
  have r := fit (Γ := B.ambient) (.logical (.premise (.succ .zero)))
  unfold Layout.Source
  rw [eq]
  exact Evaluation.startAt ⟨r.ctx,r.node,r.left,r.right⟩ (recognized (acceptsAt _))
    (Verify.apply r.ctx (acceptsAt _))

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (σ : Slots 2 31)
def book (w : Term 2) (g : Term 3) := (request E k (guard u) fit σ w g).plan

theorem pathsEq (g : Term 3) :
    (book E k u fit σ w g).pathsAt X = .unary PathCode.enumerate (addressAt u) := by
  rw [Layout.pathsAt,book,Input.plan,request,Input.atSmall,Term.subst_unary]; rfl

theorem rootEq (g : Term 3) :
    (book E k u fit σ w g).rootAt X = PathCode.start (addressAt u) := by
  rw [Layout.rootAt,book,Input.plan,request,Input.atSmall]
  simp only [addressAt,PathCode.start,
    PathCode.unary,PathCode.binary,GateCode.app,cons,Term.subst_binary,numberSubst]

def covered (g : Term 3) (v : Admissible hypotheses σ w) (P : Program 2) (z : Term 2)
    (h : Proof (book E k u fit σ w g).ambient (Route.holds P z (treeAt u)))
    (deny : ∀ y, Proof (book E k u fit σ w g).ambient (.eq (.binary P z y) .one) →
      HistoryRow L (book E k u fit σ w g).ambient ((book E k u fit σ w g).loop.size X)
        ((book E k u fit σ w g).loop.env X) ((book E k u fit σ w g).missAt y)) :
    Distinct E k (guard u) fit σ w g L := by
  let B := book E k u fit σ w g
  have f : B.Fits := (request E k (guard u) fit σ w g).make (ready E k (guard u) fit σ g v)
  refine B.covered f (source B f u (rootEq E k u fit σ g)) P z h ?_ deny
  unfold B
  rw [pathsEq]
  exact Evaluation.pathsEq _

end TreeSyntax
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer