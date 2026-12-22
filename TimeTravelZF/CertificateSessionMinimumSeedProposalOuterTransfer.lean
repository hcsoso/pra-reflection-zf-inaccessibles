import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLoop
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

variable (E : Engines) (k : Nat) (u : Term 2) (fit : Space d) (σ : Slots 2 31)
open FixedLookup (outerMiss)
open Slot (registerNode registerContext)

def branch (fit : Space d) := Formula.eq (branchValue (outer fit) (scannerAt fit)
  (registerNode (.var (n := 31) 0))) .one
def goal (fit : Space d) := outerMiss (inner (leaf d) (choices fit)) (outer fit)
  (.var (n := 31) 0)
def implies (S : Slot 2) : Procedure S [] (.imp (branch fit).neg (goal fit)) :=
  .impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
    (.conjRight (.logical (.premise .zero)))))

def node (σ : Slots 2 31) := (frame E k d u).expr (σ 0) (registerNode (.var 0))
def left (σ : Slots 2 31) := (frame E k d u).expr (σ 0) (.unary (TreeScan.scan (scannerAt fit))
  (lhs (registerNode (.var 0))))
def right (σ : Slots 2 31) := (frame E k d u).expr (σ 0) (.unary (TreeScan.scan (scannerAt fit))
  (rhs (registerNode (.var 0))))
def tableMiss := miss (PathCode.table (address u)) (node E k (d := d) u σ)
  (left E k u fit σ) (right E k u fit σ)

def aligned :
    Proof hypotheses (.eq (tableMiss E k u fit σ) ((frame E k d u).form σ (branch fit).neg)) := by
  let S := frame E k d u
  have l := ForEngine.last (Γ := hypotheses) E k u fit
  have r := S.staticTerm (Δ := hypotheses) (σ 0) .one
    (Nat.lt_of_lt_of_le (by decide : Slot.termPeak (.one (n := 31)) < 4) fit.wide)
  exact Template.pairMove 3 (Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode l (.refl _)))) r) (.refl _)

variable {G : Term 2 → Term 2}
def transfer (v : Admissible hypotheses σ w) (hg : Expressible G)
    (ctx : ∀ x, Proof hypotheses (envOk w (G x)))
    (table : Batch L w G (fun _ => tableMiss E k u fit σ)) :
    Batch L w G (fun _ => (frame E k d u).form σ (goal fit)) := by
  let h := fixed (S := frame E k d u) (L := L) (good E k d u) v (implies fit _) hg ctx
  exact h.apply (table.cast (fun _ => aligned E k u fit σ)) (Expressible.const _)
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer