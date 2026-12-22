import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterGate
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

namespace Layout

variable (B : Layout)
def position :=
  Term.binary PathCode.travel (item I (B.pathsAt X)) (B.rootAt X)
def distinct :=
  differs B.position (atInput X B.node) (atInput X B.left) (atInput X B.right)
def Distinct (L : HistoryInduction.Language) :=
  HistoryRow L [lower (size (B.pathsAt X)) (.unary .succ I),B.loop.needs X]
    (B.loop.size X) (B.loop.env X) B.distinct

def exclude (fit : B.Fits) (h : B.Distinct L) : B.Cases L := by
  let Γ := [lower (size (B.pathsAt X)) (.unary .succ I), B.loop.needs X]
  have r := fit (Γ := Γ) (.logical (.premise (.succ .zero)))
  have sym := SeedSymbols.travel (item I (B.pathsAt X)) r.root
  exact ((rejectRule r.ctx sym r.node r.left r.right).history L).apply h

end Layout

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (σ : Slots 2 31)
def Distinct (w : Term 2) (g : Term 3) (L : HistoryInduction.Language) :=
  (request E k u fit σ w g).plan.Distinct L

def exclude {G : Term 2 → Term 2} (g : Term 3) (v : Admissible hypotheses σ w)
    (hg : ∀ t, g.subst (MinimumFold.Pack.bind t) = G t)
    (ctx : ∀ t, Proof hypotheses (envOk w (G t)))
    (paths : Distinct E k u fit σ w g L) :
    Batch L w G (fun _ => (frame E k d u).form σ (goal fit)) :=
  family E k u fit σ g v hg ctx
    ((request E k u fit σ w g).plan.exclude
      ((request E k u fit σ w g).make (ready E k u fit σ g v)) paths)
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer