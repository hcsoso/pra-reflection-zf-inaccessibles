import TimeTravelZF.CertificateSessionMinimumSeedProposalActual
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

def scannerLink (h : b.scan = E.guardedScan b.k u) :
    Proof hypotheses (.eq (RootCode.guardThree b.scan)
      (LaunchLog.initial (Slot.Launch.symbols (E.guardedScan b.k u)))) := by
  rw [h]
  exact Slot.PortAgreement.protect (E.scanPass b.k u).symmEq

def firstLink (h : b.scan = E.guardedScan b.k u) (xs : Term 2) :
    Proof hypotheses (.eq ((bank b xs).language.stack b.initialSlots (origin b xs)
      (startList b.session)) (entering b E u xs)) := by
  rw [seedEq]
  let P := b.seedPorts (full xs)
  exact LaunchLog.seedStackTransfer (Reader.fields b.z b.k P) b.k (Reader.frame b.k P)
    b.initialSlots (b.seedAssumptions b.fixedArgs) (scannerLink b E u h)

def backLink (gt : 7 < b.width) (h : b.scan = E.guardedScan b.k u) (xs : Term 2) :
    Proof hypotheses (.eq ((bank b xs).language.stack b.returnSlots (resume b xs)
      (returnList b.orig b.session)) (Restricted.returning b E u xs)) := by
  rw [readerEq b (full xs) gt, ← b.returnSlotsEq (full xs)]
  let P := b.seedPorts (full xs)
  exact LaunchLog.stackTransfer (Reader.fields b.z b.k P) b.k (Reader.frame b.k P)
    (Reader.slots b.z b.k P) (Reader.assumptions b.z b.k P b.readerSend b.readerReply b.orig)
    (scannerLink b E u h)

end Restricted
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
