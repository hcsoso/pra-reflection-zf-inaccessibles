import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterClosed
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

namespace Evaluation
open Template.Unfold (arity applyRead finish skip hit grow empty)
open Base.Equations (result rows)
variable {a b c w g x y z : Term n}
def vector (a b c : Term n) := cons a (cons b (cons c .zero))
def eval (x a b c t : Term n) := equals (apply3 x a b c) (target t)

def application (f x a b c : Term n) :
    Proof Δ (.eq (.binary Base.Equations.result (apply3 (PathCode.unary f x) a b c) (.numeral 2))
      (appCode .one f (cons (apply3 x a b c) .zero))) := by
  let u := PathCode.unary f x
  let w : Term n := .numeral 3
  let A := vector a b c
  have fn := Template.Unfold.symbol (Δ := Δ) w u A 2
  have e := MP.right fn
  have rest := MP.right e
  have m := (grow (Δ := Δ) w A x .zero).eqTrans
    (mapTwo .nodeCode (.refl _) (Template.Unfold.empty _ _))
  have row := (binaryComp rows _ _ _ (MP.right rest)
    (pairAt (arity w u A 2) (Template.Unfold.vector w u A 2))).eqTrans m
  have out := applyRead (MP.left e) (MP.left rest) row
  exact finish (j := 2) (skip (by decide : 0 < 2) (skip (by decide : 1 < 2)
    (hit (MP.left fn) out)))

structure Ready (Δ : List (Formula n)) (w g a b c : Term n) where
  ctx : Proof Δ (envOk w g)
  node : Proof Δ (expression w a)
  left : Proof Δ (expression w b)
  right : Proof Δ (expression w c)

variable (h : Ready Δ w g a b c)
def applied (sym : Proof Δ (symbolOk (.numeral 3) x)) :
    Proof Δ (expression w (apply3 x a b c)) :=
  applicationOk sym (consArgs h.node (consArgs h.left (consArgs h.right (nilArgs w))))

def one (f : Program 1) (sym : Proof Δ (symbolOk (.numeral 3) x))
    (v : Row Δ w g (eval x a b c t)) :
    Row Δ w g (eval (PathCode.unary (.numeral (program f)) x) a b c (.unary f t)) := by
  let y := PathCode.unary (.numeral (program f)) x
  let σ := fun _ : Fin 1 => apply3 x a b c
  let τ : Fin 1 → Term n := Fin.cases t Fin.elim0
  have a₀ := applied h sym
  have a₁ := applied h (SeedSymbols.callOne (fixedSymbol f) sym)
  have a₂ := appOne f a₀
  have p : Link Δ w g (apply3 y a b c) (Quote.call f σ) :=
    ⟨a₁,a₂,_,equationRow h.ctx a₁ a₂ (application _ _ _ _ _)⟩
  have r : ∀ i, Link Δ w g (σ i) (Quote.nums τ i) :=
    Fin.cases ⟨a₀,numeralOk _ _,v⟩ (fun j => Fin.elim0 j)
  exact (Quote.chain h.ctx p (Quote.chain h.ctx (Quote.replaceAll h.ctx f r)
    (Quote.compile f h.ctx τ))).row

end Evaluation
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer