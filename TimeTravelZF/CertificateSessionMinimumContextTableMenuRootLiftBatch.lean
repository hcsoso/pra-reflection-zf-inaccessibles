import TimeTravelZF.CertificateSessionMinimumContextTableMenuRootLiftOuter

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer


open TreeScan.Travel.Inputs.Test (termEq)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)

namespace TowerLift
open Safe
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open ScanTable
open Template (Row)
open SeedSymbols
open TreeScan
open Slot (compiled)
open Script.Scan (nonzeroTerm)
open Dynamic.Session.PhysicalLaunch.NumberSite.DynamicSite.Callback.MountedMenu
variable {Γ : List (Formula 2)} {W G X Y Z A B U : Term 2}
variable (E : Engines) (k : Nat)
set_option maxHeartbeats 135000
attribute [local irreducible] Arithmetic.Certificate.program

open MinimumFold.Pack.ContextCode (Batch assumptions shrink)
open Uniform (hypotheses)
open PathFold.Packed
open LaunchCode (scannerAt choices leaf inner outer ForEngine.frame)
variable {σ : Slots 2 31} {d : Nat} {L : HistoryInduction.Language}

open Dynamic.Session.PhysicalLaunch.ProofPort (Stack)
open MinimumFold.Pack.ContextCode (substituted aligned)
open ScanTable.LaunchCode (Joint.frameAt)
variable {H : Term 2 → Term 2}

def batch (u : Term 2) (fit : LaunchCode.Space d) (cap : required k ≤ d)
    (h : Stack (LaunchCode.Joint.frameAt E k d u) σ W H) (z : Term 31) (small : Slot.termPeak z < d) :
    Exclude.AtBase (LaunchCode.Joint.frameAt E k d u) σ W H L (Root.riseAt k (scannerAt fit) z) := by
  let S := LaunchCode.ForEngine.frame E k d u
  let D := Root.riseAt k (scannerAt fit) z
  let r := build (L := L) E k u fit cap h.valid z small
  refine ⟨_,substituted h.expr r.code,fun xs => ?_⟩
  let row : Template.HistoryRow L hypotheses W (H xs) (S.form (direct (σ 0)) D) :=
    ⟨_,MinimumFold.Pack.ContextCode.specialize (h.ctx xs) r⟩
  exact (row.cast (Uniform.Fields.sameForm S _ _ (MinimumFold.Pack.ContextCode.aligned h.valid) D)).check

def rises (u : Term 2) (fit : LaunchCode.Space d) (cap : required k ≤ d)
    (h : Stack (LaunchCode.Joint.frameAt E k d u) σ W H) :
    Root.Rises (LaunchCode.Joint.frameAt E k d u) σ W H L k fit :=
  ⟨batch E k u fit cap h (Root.left (.var 0)) (Nat.lt_of_lt_of_le
      (by decide : Slot.termPeak (Root.left (.var (n := 31) 0)) < 4) fit.wide),
    batch E k u fit cap h (Root.right (.var 0)) (Nat.lt_of_lt_of_le
      (by decide : Slot.termPeak (Root.right (.var (n := 31) 0)) < 4) fit.wide)⟩

end TowerLift
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
