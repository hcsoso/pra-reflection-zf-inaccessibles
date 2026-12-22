import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterBatch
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

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (σ : Slots 2 31)
def request (w : Term 2) (g : Term 3) : Input where
  width := w
  context := g
  paths := .unary PathCode.enumerate (address u)
  root := PathCode.start (address u)
  node := node E k (d := d) u σ
  left := left E k u fit σ
  right := right E k u fit σ

def ready (g : Term 3) (v : Admissible hypotheses σ w) :
    (request E k u fit σ w g).Good := by
  have r := (frame E k d u).exprOk (good E k d u) (σ 0) (v.valid 0)
  exact ⟨SeedSymbols.start (checkedBinary _),r _,r _,r _⟩

def Paths (w : Term 2) (g : Term 3) (L : HistoryInduction.Language) :=
  (request E k u fit σ w g).plan.Cases L

def deliver (g : Term 3) (v : Admissible hypotheses σ w)
    (ctx : ∀ t, Proof hypotheses (envOk w (g.subst (MinimumFold.Pack.bind t))))
    (paths : Paths E k u fit σ w g L) :
    Batch L w (fun t => g.subst (MinimumFold.Pack.bind t))
      (fun _ => (frame E k d u).form σ (goal fit)) := by
  have b := (request E k u fit σ w g).run (ready E k u fit σ g v) paths ctx
  exact transfer E k u fit σ v ⟨g,fun _ => rfl⟩ ctx b

def family {G : Term 2 → Term 2} (g : Term 3) (v : Admissible hypotheses σ w)
    (hg : ∀ t, g.subst (MinimumFold.Pack.bind t) = G t)
    (ctx : ∀ t, Proof hypotheses (envOk w (G t)))
    (paths : Paths E k u fit σ w g L) :
    Batch L w G (fun _ => (frame E k d u).form σ (goal fit)) :=
  (deliver E k u fit σ g v (fun t => by rw [hg]; exact ctx t) paths).context
    (fun t => by rw [hg]; exact .refl _)
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer