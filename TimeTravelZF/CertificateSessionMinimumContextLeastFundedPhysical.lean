import TimeTravelZF.CertificateSessionMinimumContextLeastFundedCharge
import TimeTravelZF.CertificateSessionMinimumPhysicalReady

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.PhysicalLaunch.FirstIssues.LeastStep

set_option maxHeartbeats 450000
set_option pp.maxSteps 75
set_option maxRecDepth 8000

variable (b : Setup) (scan : Term 2 → Term 2) (xs : Term 2)

/-- The catalogue varies with the proof argument. Both price and gate are
    compiled against the same frame used to run the physical controller. -/
def chargeWire (fit : (SiteCredit.spaceCapacity b.k).width ≤ b.width) :
    SiteCredit.Wire (slotAt b.k b.C b.ports b.z scan xs) b.session := by
  let w := fieldsAt b.k b.C b.ports b.z scan xs
  let P := channelsAt b.k b.C b.ports scan xs
  let S := slotAt b.k b.C b.ports b.z scan xs
  have h := installed b.k b.C b.ports scan xs
  let s := (SiteCredit.spaceCapacity b.k).fits S fit
  let sel := (w.bind b.k P).replies b.k (Uniform.Fields.frameWidth b.k)
  exact SiteCredit.screened w P b.k (controllerSend b.k sel b.rest)
    (controllerReply b.k sel b.back) (.zero 2) _ h.gate rfl s.screen

def siteCharges (fit : (SiteCredit.spaceCapacity b.k).width ≤ b.width)
    (load : (loadCapacity b.k).width ≤ b.width) :
    Charges (slotAt b.k b.C b.ports b.z scan xs) b.session :=
  SiteCredit.charges (D := b.session) (slot := slotAt b.k b.C b.ports b.z scan xs)
    (b.chargeWire scan xs fit) ((loadCapacity b.k).fits (slotAt b.k b.C b.ports b.z scan xs) load).toSeedRoom fit

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
