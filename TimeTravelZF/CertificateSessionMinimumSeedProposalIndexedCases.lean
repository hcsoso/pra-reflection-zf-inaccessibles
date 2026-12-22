import TimeTravelZF.CertificateSessionMinimumSeedProposalIndexed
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

open Inaccessible.Induction.Transfer
namespace VaryingMenu
open MountedMenu.Raw (Indexed)
open Extended (extraWidth)
open ScanTable.LaunchCode.ForEngine.Outer (Distinct)
open ScanTable.LaunchCode.ForEngine.Outer
variable (e : Indexed)
attribute [local irreducible] Arithmetic.Certificate.program


variable {σ : Slots 2 31} {w : Term 2} {G H : Term 2 → Term 2} {Δ : List (Formula 31)}
variable {l : List (Aux.F × Aux.Num)} {f : Program 3} {m : Nat}

def PathCases (e : Indexed) (s : DynamicSite) (k : Nat) (u : Term 2) (fit : Space d) :=
  let E := production s
  let x := TreeSyntax.guard u
  let F := frameAt E k d x
  ∀ {σ : Slots 2 31} {w : Term 2} {H : Term 2 → Term 2},
    Stack F σ w H → Facts F σ w H (language k) fit → Bans e k σ w H →
    ∀ g : Term 3, (∀ t, g.subst (MinimumFold.Pack.bind t) =
      ProofPort.stack F σ H (ScanTable.LaunchCode.Joint.scope fit) t) →
      Nonempty (Distinct E k x fit σ w g (language k))

local notation "engine" => production s
local notation "keyU" => TreeSyntax.guard u

theorem fromStock (fit : Space d) (cap : Main.required ≤ d) (more : extraWidth (e.entries b.k) ≤ b.width)
    (capacity : Clearance b d) (eq : b.scan = (production s).guardedScan b.k keyU)
    (h : Stack (bank b) σ w G) (target : Stack (frameAt engine b.k d keyU) σ w H)
    (ctx : ∀ xs, Proof hypotheses (.eq (ProofPort.stack (mounted b keyU s room) σ G Δ xs) (H xs)))
    (r : Raw.Indexed.Result e b room s keyU (language b.k) σ w G Δ (.var 0))
    (paths : PathCases e s b.k u fit) :
    Nonempty (Batch (language b.k) w H (fun _ => goalAt engine b.k keyU σ)) := by
  obtain ⟨old⟩ := Root.prior h r.old
  obtain ⟨facts⟩ := Exclude.result fit h target eq capacity.left capacity.right ctx old
  have raw := bans b keyU s room e more ctx r
  obtain ⟨closed⟩ := Main.finish engine b.k u fit cap target (paths target facts raw)
  exact Restricted.fromStock b keyU s room fit capacity eq h target ctx r.old closed

theorem both (fit : Space d) (cap : Main.required ≤ d) (more : extraWidth (e.entries b.k) ≤ b.width)
    (capacity : Clearance b d)
    (eq : b.scan = (production s).guardedScan b.k keyU)
    (v : Supply b keyU s room e l f m)
    (paths : PathCases e s b.k u fit) :
    Nonempty (Back b engine keyU) ∧ Nonempty (Front b engine keyU) := by
  obtain ⟨first⟩ := initialStock b keyU s room e v
  obtain ⟨last⟩ := returnStock b keyU s room e v
  obtain ⟨a⟩ := fromStock b u s room e fit cap more capacity eq (sourceStart b) (frontStack b engine keyU d)
    (mountedFirst b engine keyU s room capacity.gt capacity.contexts eq) first paths
  obtain ⟨z⟩ := fromStock b u s room e fit cap more capacity eq (sourceBack b) (backStack b engine keyU d)
    (mountedBack b engine keyU s room capacity.gt capacity.contexts eq) last paths
  exact ⟨Suffix.compile (f := b.returnCtx engine keyU) (g := fun _ => goalAt engine b.k keyU b.returnSlots) z,
    Suffix.compile (f := b.initialCtx engine keyU) (g := fun _ => goalAt engine b.k keyU b.initialSlots) a⟩

end VaryingMenu
end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
