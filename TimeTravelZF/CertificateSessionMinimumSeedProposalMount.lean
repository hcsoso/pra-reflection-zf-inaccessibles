import TimeTravelZF.CertificateSessionMinimumSeedProposalLink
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

def mounted := Successor.bank (s := s) u b room

theorem shared (xs : Term 2) :
    Slot.Shared (mounted b u s room xs) (bank b xs) := by
  unfold mounted Successor.bank Switch.Mount.frame
  exact shares _ _ _ _

theorem mountedArity (xs : Term 2) : (mounted b u s room xs).arity = b.width := by
  simp only [mounted, Successor.bank, Switch.Mount.frame, Switch.Mount.put, Sheet.tableSlot,
    Setup.width, MinimumFold.Pack.Physical.d, MinimumFold.Pack.slotAt, Uniform.Fields.frame,
    Slot.Ports.slots, MinimumFold.Pack.channelsAt, MinimumFold.Pack.variablePorts,
    MinimumFold.Pack.searchPorts,Setup.ports,Uniform.Fields.bind,
    Admission.Verify.Issue.Journal.Return.Blueprint.channels, Uniform.Fields.modePorts,
    Uniform.Fields.launchPorts, Uniform.Fields.servicePorts,Uniform.Fields.Searches.ports,
    Dynamic.Session.PhysicalLaunch.ports,Uniform.Fields.fullPorts,Uniform.Fields.responsePorts,
    Slot.Ports.guarded,Catalogue.synchronized,Uniform.Fields.reserveScreen,
    Uniform.Fields.receiverPorts,Uniform.Fields.cataloguePorts,Slot.Ports.sized]

theorem mountedSession (gt : 7 < b.width) (xs : Term 2) :
    realize b.k (parts b.k) (mounted b u s room xs) = b.session := by
  rw [realizeEq _ _ (by rw [mountedArity]; exact gt)]
  simp only [mountedArity]
  exact standardEq b gt

def mountedFirst (gt : 7 < b.width) (le : needed b.k b.orig ≤ b.width)
    (h : b.scan = E.guardedScan b.k u) (xs : Term 2) :
    Proof hypotheses (.eq (ProofPort.stack (mounted b u s room) b.initialSlots (origin b)
      (startList b.session) xs) (entering b E u xs)) := by
  have eq := agreeOn b.k (L := startList) (shared b u s room xs) (startBudget b.k)
    (by rw [mountedArity]; exact (Nat.max_le.mp le).1) (mountedSession b u s room gt xs)
    b.initialSlots (origin b xs)
  unfold ProofPort.stack
  rw [eq]
  exact firstLink b E u h xs

def mountedBack (gt : 7 < b.width) (le : needed b.k b.orig ≤ b.width)
    (h : b.scan = E.guardedScan b.k u) (xs : Term 2) :
    Proof hypotheses (.eq (ProofPort.stack (mounted b u s room) b.returnSlots (resume b)
      (returnList b.orig b.session) xs) (Restricted.returning b E u xs)) := by
  have eq := agreeOn b.k (L := returnList b.orig) (shared b u s room xs) (backBudget b.k b.orig)
    (by rw [mountedArity]; exact (Nat.max_le.mp le).2) (mountedSession b u s room gt xs)
    b.returnSlots (resume b xs)
  unfold ProofPort.stack
  rw [eq]
  exact backLink b E u gt h xs

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
