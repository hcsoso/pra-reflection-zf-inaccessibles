import TimeTravelZF.CertificateSessionMinimumSeedProposalController
import TimeTravelZF.CertificateSessionMinimumContextTableConcrete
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

/-- Once syntax and coverage agree on the proof program there are no further
    choices of tickets, reply handlers, price generators or restart codes. -/
theorem concrete (h : Concrete.width k ≤ m) (size : targetSize k ≤ d)
    (outer : DynamicProofs (Concrete.site h) k u
      (ScanTable.LaunchCode.enough (Nat.max_le.mp size).1))
    (inner : Runs (production (Concrete.site h)) k u) : Results k :=
  withController u (Concrete.site h) k m _ size (Concrete.proof h) (Concrete.wide h)
    (Concrete.fits h) outer inner

theorem chosen (outer : DynamicProofs (Concrete.chosen k) k u
      (ScanTable.LaunchCode.enough (d := targetSize k) (Nat.le_max_left _ _)))
    (inner : Runs (production (Concrete.chosen k)) k u) : Results k :=
  concrete u k (Concrete.width k) (Nat.le_refl _) (Nat.le_refl _) outer inner

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
