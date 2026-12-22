import TimeTravelZF.CertificateSessionMinimumSeedProposalBoth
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
variable (k : Nat) (C : Codes) (m : Nat)

def physicalSize (k : Nat) := max (launchWidth k)
  (max Switch.Visible.width (max (Root.capacityFor k Index.sites (.zero 3))
   (max (max 8 (needed k .zero)) (max (max (Root.sourceWidth k) (Exclude.width k))
   (max (max (physicalCapacity k).width menuCapacity.width)
     (max (Sheet.tableWidth k Index.sites)
       (max (Slot.formulaPeak Procedure.fieldSchema + 1) (loadCapacity k).width)))))))

def targetSize (k : Nat) := max ScanTable.LaunchCode.span
  (max (Root.targetWidth k) (max (Exclude.width k) (TowerLift.required k)))

def blank (k : Nat) (C : Codes) (s : DynamicSite) (u : Term 2) : Setup :=
  ⟨k,C,⟨guardedRoot k u,.zero,.zero⟩,.zero,.zero,.zero,.zero,
    (production s).guardedScan k u,.zero 2,fun _ => .zero,physicalSize k⟩

def DynamicProofs (s : DynamicSite) (k : Nat) (u : Term 2) (fit : Space d) :=
  ∀ {σ : Slots 2 31} {w : Term 2} {G : Term 2 → Term 2},
  Stack (frameAt (production s) k d u) σ w G →
  Nonempty (OuterChecks (frameAt (production s) k d u) σ w G (language k) fit)

theorem launchBoth (fit : Space d) (large : targetSize b.k ≤ d)
    (space : physicalSize b.k ≤ b.reserve) (orig : b.orig = .zero)
    (eq : b.scan = (production s).guardedScan b.k u)
    (cert : Certifies s b.k m (language b.k)) (gt : 3 < m) (le : (Callback.budget b.k).width ≤ m)
    (gate : Generates b.C.gate) (links : Root.Installed u b room s Index.sites (.zero 3))
    (dynamic : DynamicProofs s b.k u fit) :
    Nonempty (Back b (production s) u) ∧ Nonempty (Front b (production s) u) := by
  have h := Nat.le_trans space b.reserved
  simp only [physicalSize,Nat.max_le] at h
  obtain ⟨_,_,_,⟨wide,ctx⟩,⟨source,left⟩,⟨cap,menu⟩,tableFit,lt,rows⟩ := h
  simp only [targetSize,Nat.max_le] at large
  obtain ⟨_,target,right,tower⟩ := large
  have bounds : Clearance b d := ⟨wide,by rw [orig]; exact ctx,source,target,left,right,tower⟩
  have supply : Supply b u s room Index.sites (.zero 3) m :=
    ⟨⟨cert⟩,gt,le,cap,menu,gate,tableFit,fun _ a => a,lt,rows,links⟩
  obtain ⟨first⟩ := dynamic (frontStack b (production s) u d)
  obtain ⟨last⟩ := dynamic (backStack b (production s) u d)
  exact both b u s room fit bounds eq supply first last

theorem withController (fit : Space d) (large : targetSize k ≤ d)
    (cert : Certifies s k m (language k)) (gt : 3 < m) (le : (Callback.budget k).width ≤ m)
    (dynamic : DynamicProofs s k u fit) (run : Runs (production s) k u) : Results k := by
  obtain ⟨c,ok,reduce⟩ := reduceToTable k
  let B := blank k c s u
  have gate : Generates c.gate := (ok B.session rfl (.zero 1)).gate
  have h : physicalSize k ≤ B.width := B.reserved
  have space := (Nat.max_le.mp h).2
  have side := (Nat.max_le.mp space).1
  have capacity := (Nat.max_le.mp (Nat.max_le.mp space).2).1
  let D := Root.install u B side s Index.sites (.zero 3)
  have links := Root.installed u B side s Index.sites (.zero 3) capacity
  obtain ⟨⟨r⟩,⟨a⟩⟩ := launchBoth D u s _ m fit large (Nat.le_refl _) rfl rfl
    cert gt le gate links dynamic
  have size : launchWidth k ≤ D.reserve := Nat.le_max_left _ _
  exact reduce (D.afterCode r.code) a.code rfl rfl size r.expr a.expr
    (scanned D (production s) u size rfl rfl run r a)

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
