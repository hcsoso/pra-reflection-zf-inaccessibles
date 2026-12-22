import TimeTravelZF.CertificateSessionMinimumSeedProposalBase
import TimeTravelZF.CertificateSessionMinimumContextTableMenuRootLiftBatch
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
set_option maxHeartbeats 190000
set_option maxRecDepth 7800
set_option pp.maxSteps 160



open Uniform.Fields
open Inaccessible.Induction.Provenance
open Admission.Verify.Issue.Journal.Return.Blueprint
variable (b : Setup) (seed : Term 2 → Term 2)



open Inaccessible.Induction.Transfer (Index.bodies)
open Uniform (law unaryLaw atArity)


open Uniform.Fields.SeedScanner (Engines)
open Pattern (extend)
open ContextCode (Batch)
open ScanTable.LaunchCode (Space)
open ScanTable.LaunchCode.Joint (goalAt frameAt Cases close)
variable (E : Engines) (u : Term 2)


open Uniform.Fields.SeedScanner
open ScanTable.LaunchCode.Joint (Pending checked)
open Dynamic.Session.PhysicalLaunch.NumberSite.DynamicSite.Callback.MountedMenu.Exclude (Facts)

namespace Restricted
open Suffix (full Compiled)
open Dynamic.Session.PhysicalLaunch.ProofPort (Stack)
variable {d : Nat}

open Dynamic.Session.PhysicalLaunch
open PathFold.Packed
open Uniform.Fields.LaunchLog (firstWidth)

open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Slot.Shared.Visible
open Dynamic.Session

open NumberSite NumberSite.DynamicSite NumberSite.DynamicSite.Callback
open NumberSite.DynamicSite.Callback.MountedMenu
variable (s : DynamicSite) (room : Switch.Visible.width ≤ b.width)

open FirstIssues
open Admission.Verify.Ticket (Generates)
open ScanTable.LaunchCode.Joint (OuterChecks checkedRoot)
open Pattern (Slots)
open Exclude (AtBase)

variable {l : List (Aux.F × Aux.Num)} {f : Program 3} {m : Nat}
variable {σ : Slots 2 31} {w : Term 2} {G H : Term 2 → Term 2} {Δ : List (Formula 31)}

structure Clearance (b : Setup) (d : Nat) : Prop where
  gt : 7 < b.width
  contexts : needed b.k b.orig ≤ b.width
  source : Root.sourceWidth b.k ≤ b.width
  target : Root.targetWidth b.k ≤ d
  left : Exclude.width b.k ≤ b.width
  right : Exclude.width b.k ≤ d

  tower : TowerLift.required b.k ≤ d

abbrev DynamicChecks (b : Setup) (u : Term 2) (s : DynamicSite) (fit : Space d)
    (σ : Slots 2 31) (w : Term 2) (H : Term 2 → Term 2) :=
  OuterChecks (frameAt (production s) b.k d u) σ w H (language b.k) fit

local notation "engine" => production s
theorem fromStock (fit : Space d) (capacity : Clearance b d)
    (eq : b.scan = (production s).guardedScan b.k u)
    (h : Stack (bank b) σ w G) (target : Stack (frameAt engine b.k d u) σ w H)
    (ctx : ∀ xs, Proof hypotheses (.eq (ProofPort.stack (mounted b u s room) σ G Δ xs) (H xs)))
    (r : Root.Result b room s u (language b.k) σ w G Δ (.var 0))
    (dyn : DynamicChecks b u s fit σ w H) :
    Nonempty (Batch (language b.k) w H (fun _ => goalAt engine b.k u σ)) := by
  obtain ⟨old⟩ := Root.prior h r
  obtain ⟨facts⟩ := Exclude.result fit h target eq capacity.left capacity.right ctx old
  obtain ⟨param⟩ := Root.result fit h target eq capacity.source capacity.target ctx r (TowerLift.rises engine b.k u fit capacity.tower target)
  exact checkedRoot engine b.k u target.valid target.expr target.ctx facts dyn param

theorem both (fit : Space d) (capacity : Clearance b d)
    (eq : b.scan = (production s).guardedScan b.k u)
    (v : Supply b u s room l f m)
    (start : DynamicChecks b u s fit b.initialSlots firstWidth (entering b engine u))
    (back : DynamicChecks b u s fit b.returnSlots LaunchLog.launchWidth (Restricted.returning b engine u)) :
    Nonempty (Back b engine u) ∧ Nonempty (Front b engine u) := by
  obtain ⟨first⟩ := initialStock b u s room v
  obtain ⟨last⟩ := returnStock b u s room v
  obtain ⟨a⟩ := fromStock b u s room fit capacity eq (sourceStart b) (frontStack b engine u d)
    (mountedFirst b engine u s room capacity.gt capacity.contexts eq) first start
  obtain ⟨z⟩ := fromStock b u s room fit capacity eq (sourceBack b) (backStack b engine u d)
    (mountedBack b engine u s room capacity.gt capacity.contexts eq) last back
  exact ⟨Suffix.compile (f := b.returnCtx engine u) (g := fun _ => goalAt engine b.k u b.returnSlots) z,
    Suffix.compile (f := b.initialCtx engine u) (g := fun _ => goalAt engine b.k u b.initialSlots) a⟩

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
