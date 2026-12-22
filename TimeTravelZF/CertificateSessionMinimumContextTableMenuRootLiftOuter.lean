import TimeTravelZF.CertificateSessionMinimumContextTableMenuRootLiftInner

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

def viaOuter {S : Slot 2} {m : Nat} {σ : Slots 2 m} (ctx : Proof Γ (envOk W G))
    (ok : S.Good Γ) (v : Admissible Γ σ W) (space : ScanTable.Space S)
    (p q : Program 3) (z : Term m)
    (h : Row Γ W G (S.form σ (.imp (accepted (Root.old k) z) (accepted (Reader.scanner p) z)))) :
    Row Γ W G (S.form σ (Root.riseAt k (FixedBook.full p q) z)) := by
  have pass : Procedure S [] (.imp (.imp (accepted (Root.old k) z) (accepted (Reader.scanner p) z))
      (Root.riseAt k (FixedBook.full p q) z)) :=
    .impIntro (.impIntro ((ScanTable.Lift.transfer space (Reader.scanner p) FixedBook.listRule q z).impElim
      (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))
  let row := pass.run ok v (ClaimCode.Path.fromEnv ctx)
  have well := arrowOk (acceptedOk ok v (Root.old k) z) (acceptedOk ok v (FixedBook.full p q) z)
  exact ⟨_,applyRow ctx well row.check h.check⟩

def build (u : Term 2) (fit : LaunchCode.Space d) (cap : required k ≤ d)
    (v : Admissible hypotheses σ W) (z : Term 31) (small : Slot.termPeak z < d) :
    Template.HistoryRow L (MinimumFold.Pack.ContextCode.assumptions W) (W.subst shrink) (.var 1)
      (((LaunchCode.ForEngine.frame E k d u).form (direct (σ 0)) (Root.riseAt k (scannerAt fit) z)).subst shrink) := by
  rw [Rename.slotForm]
  let S := Rename.slot shrink (LaunchCode.ForEngine.frame E k d u)
  have ok : S.Good (MinimumFold.Pack.ContextCode.assumptions W) := MinimumFold.Pack.ContextCode.symbols W
    (LaunchCode.ForEngine.good E k d u)
  have valid := MinimumFold.Pack.ContextCode.valid v
  have ctx : Proof (MinimumFold.Pack.ContextCode.assumptions W) (envOk (W.subst shrink) (.var 1)) := .logical (.premise .zero)
  have a : S.compiled (MinimumFold.Pack.ContextCode.assumptions W) (S.symbols 0) (leaf d) := LaunchCode.mainCode S
  have b : S.compiled (MinimumFold.Pack.ContextCode.assumptions W) (E.value (Specialize.extra k) (shrink 0) (shrink 0) (shrink 1))
      (choices fit) := by
    have e : S.compiled (MinimumFold.Pack.ContextCode.assumptions W) ((E.menu k).subst shrink) (choices fit) :=
      LaunchCode.auxCode S ⟨0,Nat.lt_trans (by decide : 0 < 3) fit.wide⟩
    simp only [Engines.menu,Engines.value,Term.subst_ternary,Term.subst] at e
    exact e
  have space := LaunchCode.capacity.fits S (Nat.max_le.mp fit.fits).1
  have room := (Slot.variableCapacity 29).fits S (Nat.max_le.mp fit.fits).2
  let r := viaInner E k (shrink 0) (shrink 1) ctx ok valid space cap (ok 0) a b z small
  exact (viaOuter k ctx ok valid room.lookup.book.room.scan
    (inner (leaf d) (choices fit)) (outer fit) z r).history L

end TowerLift
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
