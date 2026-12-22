import TimeTravelZF.CertificateSessionHistoryStartRestart
import TimeTravelZF.CertificateSessionServiceFrame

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

open Dynamic.Session (controllerSend controllerReply serviceWidth)

/-- The certificate check reads only the policy and the input frame.
    The command table is built afterwards using the resulting ports. -/
def serviceCandidatePorts (selector : Program 3) :=
  z.candidatePorts k (servicePorts k P) (controllerSend k selector rest)
    (controllerReply k selector fallback) orig scan code

def serviceCandidateMinimum (selector : Program 3) (minimum : Program 2) :=
  let Q := z.serviceCandidatePorts k P rest fallback orig scan code selector
  let r := z.serviceActions k Q rest fallback selector minimum
  z.candidateMinimum k (servicePorts k P) (controllerSend k selector rest)
    (controllerReply k selector fallback) orig scan code r.minimum

def serviceCandidateRestart (selector : Program 3) (minimum : Program 2)
    (done : z.serviceCandidateMinimum k P rest fallback orig scan code selector minimum) :
    let Q := modePorts k (z.serviceCandidatePorts k P rest fallback orig scan code selector)
    let w := selected k z Q
    let ch := channels k Q
    let u := (w.withJournal k ch).screenedJournal k ch
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom := by
  let R := servicePorts k P
  let Q := z.serviceCandidatePorts k P rest fallback orig scan code selector
  let r := z.serviceActions k Q rest fallback selector minimum
  have h : serviceWidth k ≤ Q.minimumArity :=
    Nat.le_trans (Nat.le_max_right P.minimumArity _) (Nat.le_max_left _ _)
  exact z.candidateRestart k R (controllerSend k selector rest) (controllerReply k selector fallback)
    orig scan code r (z.checkedFixed k Q rest fallback h selector minimum) done

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
