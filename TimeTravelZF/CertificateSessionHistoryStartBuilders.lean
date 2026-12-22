import TimeTravelZF.CertificateSessionHistoryStartSample
import TimeTravelZF.CertificateSessionHistoryStartCombine

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 350000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Pattern (eval)
open Stopping (two)
open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Transfer.Funded (Model)
open LaunchLog (frameAt baseAt stackAt initial reads)
open Slot.Launch.Instance (condition)
variable {l : Nat} {A : Signed.Formula}

namespace Reader
variable (M : Model) (init : Program 1) (policy : Program 3) (bound : A.arity ≤ l)
variable (cat : M.catalogue = Volume.bodies (Matrix.book A bound))

def major :=
  (Slot.Launch.matrixRow M k init policy bound cat
    (Slot.Launch.Instance.fits 29 M k init policy A bound)
    (Slot.Launch.Instance.good 29 M k init policy A bound)
    (slots z k P) (valid z k P) (scope z k P rest fallback orig scan)).code

def package (k : Nat) (reader menu : Term 2) :=
  LaunchLog.combine (language k) reader menu

theorem correctPackage (reader menu : Term 2)
    (scanner : Pattern.eval (Stopping.two l A.code) scan = program (Volume.controller k A bound))
    (hit : physical z k P rest fallback orig scan M init policy bound menu)
    (proof : Pattern.eval (Stopping.two l A.code) reader =
      Pattern.eval (Stopping.two l A.code) (major z k P rest fallback orig scan M init policy bound cat)) :
    let h := z.sample k P rest fallback orig scan (package k reader menu)
    Pattern.eval (Stopping.two l A.code) h.observed = Pattern.eval (Stopping.two l A.code) h.expected := by
  apply accepted z k P rest fallback orig scan _ M init policy bound cat menu scanner hit
  exact reads.assembled hit proof

theorem retainPackage (reader menu : Term 2)
    (scanner : Pattern.eval (Stopping.two l A.code) scan = program (Volume.controller k A bound))
    (hit : physical z k P rest fallback orig scan M init policy bound menu)
    (proof : Pattern.eval (Stopping.two l A.code) reader =
      Pattern.eval (Stopping.two l A.code) (major z k P rest fallback orig scan M init policy bound cat)) :
    Pattern.eval (Stopping.two l A.code) (z.candidatePorts k P rest fallback orig scan (package k reader menu)).scan =
      program (Volume.controller k A bound) :=
  z.exactCandidate k P rest fallback orig scan _ scanner
    (correctPackage z k P rest fallback orig scan M init policy bound cat reader menu scanner hit proof)

end Reader
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
