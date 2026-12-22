import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseSite
import TimeTravelZF.CertificateSessionMinimumSeedCargoWidth
import TimeTravelZF.CertificateSessionMinimumSeedScannerRead
import TimeTravelZF.CertificateSessionMinimumSeedFixSetup
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Scan Assembly Parameter
open Inaccessible Inaccessible.Induction
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.MinimumBody.Opaque (Codes)
open Dynamic.Session.Seed (routeSchema)
open Uniform (hypotheses width)
open Uniform.Fields (SeedArgs)
open Template (HistoryRow)
open Slot.Launch (Symbols)
open Template.Standard (Admissible)
set_option maxHeartbeats 175000
set_option maxRecDepth 9000
set_option pp.maxSteps 160



open Uniform.Fields

def baseSpace (k extra : Nat) : Nat :=
  max (max (LaunchBase.capacity k).width SeedScanner.capacity.width)
    (max (LaunchBase.cargoWidth k) extra)

variable (b : Setup)

theorem baseFits {extra : Nat} (h : baseSpace b.k extra ≤ b.reserve) (xs : Term 2) (T : Symbols) :
    let S := b.z.seedFrame b.k (b.seedPorts xs) T
    LaunchBase.Room b.k S ∧ SeedScanner.Room S ∧ LaunchBase.cargoWidth b.k ≤ S.arity ∧
      extra ≤ S.arity := by
  let S := b.z.seedFrame b.k (b.seedPorts xs) T
  have wide : baseSpace b.k extra ≤ S.arity := by
    rw [show S.arity = b.width from b.rootWidth xs T]
    exact Nat.le_trans h b.reserved
  obtain ⟨a,c⟩ := Nat.max_le.mp wide
  obtain ⟨u,v⟩ := Nat.max_le.mp a
  exact ⟨(LaunchBase.capacity b.k).fits S u,SeedScanner.capacity.fits S v,Nat.max_le.mp c⟩

theorem configureBaseAll (k : Nat) :
    ∃ (C : Codes) (xs : Term 2), Encodes xs ∧
      ∀ extra z ticket reply orig scan proof,
        let u := configureEntry k (baseSpace k extra) C z ticket reply orig xs scan proof
        ∃ B, (u.install B).preserved ∧ routeSpace k ≤ (u.install B).reserve ∧
          baseSpace k extra ≤ (u.install B).reserve := by
  obtain ⟨C,xs,h,all⟩ := configureEntryAll k
  exact ⟨C,xs,h,fun extra => all (baseSpace k extra)⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
