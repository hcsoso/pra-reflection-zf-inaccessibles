import TimeTravelZF.CertificateSessionMinimumPhysicalPlan
import TimeTravelZF.CertificateSessionMinimumRestartPack
import TimeTravelZF.CertificateSessionMinimumPriceWidth
import TimeTravelZF.CertificateSessionServiceCapacityDerive

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
open Program PRLogic PRA Parameter
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic Dynamic.Session
open MinimumBody MinimumBody.Opaque
open AmbientData.FramePack (readSlot)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- All the generated entry programs depend only on k and the price
    argument. In particular choosing their compiler does not require
    knowing the scanner it will help certify. -/
theorem uniformCodes (k : Nat) : ∃ C : Codes, ∀ D : Session, D.k = k → C.Fueled D := by
  let E : Session := ⟨k,.zero 1,.zero 1,.zero 1,.zero 1,.zero 3,.zero 3,.zero 3,.zero 2⟩
  obtain ⟨C,e⟩ := Codes.generators E
  refine ⟨C,fun D eq f => ?_⟩
  subst k
  exact ⟨(e f).gate,(e f).check,(e f).physical,(e f).next,(e f).resume⟩

def returnSpace (k : Nat) : Capacity (Restart.Cutoff.Guarded.Return.Room k) := by
  derive_service_capacity

def reserveFor (k : Nat) :=
  max (max (loadCapacity k).width (returnSpace k).width)
    (max (minimumWidth k) (priceWidth k))

theorem enough (D : Session) (n d : Nat) (h : reserveFor D.k ≤ d) :
    Opaque.Restart.Ready D n d ∧ ∀ A, Opaque.Render.Context.PriceRoom d D A := by
  have e := Nat.max_le.mp h
  let S := readSlot n d Opaque.Restart.param
  exact ⟨⟨((loadCapacity D.k).fits S (Nat.max_le.mp e.1).1).toSeedRoom,
    (returnSpace D.k).fits S (Nat.max_le.mp e.1).2,(Nat.max_le.mp e.2).1⟩,
    fun A => priceRoom (D := D) (Nat.max_le.mp e.2).2 A⟩

namespace Setup
variable (b : Setup)

def width := d b.k b.C b.ports b.z

def session :=
  let w := fieldsAt b.k b.C b.ports b.z (fun _ => .zero) .zero
  let ch := channelsAt b.k b.C b.ports (fun _ => .zero) .zero
  Uniform.Fields.Searches.process w b.k ch b.rest b.back (.zero 2)

theorem reserved : b.reserve ≤ b.width :=
  Nat.le_trans (show b.reserve ≤ b.ports.minimumArity from Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _)
      (atLeast b.k b.C b.ports (fun _ => .zero) .zero))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

theorem ready (h : reserveFor b.k ≤ b.reserve) : Opaque.Restart.Ready b.session 33 b.width :=
  (enough b.session 33 b.width (Nat.le_trans h b.reserved)).1

theorem priced (h : reserveFor b.k ≤ b.reserve) (A : Aux.F) :
    Opaque.Render.Context.PriceRoom b.width b.session A :=
  (enough b.session 33 b.width (Nat.le_trans h b.reserved)).2 A

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
