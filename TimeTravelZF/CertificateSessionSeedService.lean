import TimeTravelZF.CertificateSessionSeedResolve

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
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)


variable (selector : Program 3) (minimum : Program 2)

def seedActions :=
  z.serviceActions k (launchPorts k (servicePorts k P) T.scan) rest fallback selector minimum

def seedService
    (v : Admissible hypotheses σ width)
    (row : z.seedScanner k (servicePorts k P) (controllerSend k selector rest)
      (controllerReply k selector fallback) T a σ)
    (entry : z.seedEntry k (servicePorts k P) (controllerSend k selector rest)
      (controllerReply k selector fallback) T a σ)
    (minRow : z.seedMinimum k (servicePorts k P) (controllerSend k selector rest)
      (controllerReply k selector fallback) T a σ v minimum) :
    z.seedResult k (servicePorts k P) (controllerSend k selector rest)
      (controllerReply k selector fallback) T a σ := by
  let Q := launchPorts k (servicePorts k P) T.scan
  have h : serviceWidth k ≤ Q.minimumArity :=
    Nat.le_trans (Nat.le_max_right P.minimumArity _) (Nat.le_max_left _ _)
  let r := z.seedActions k P rest fallback T selector minimum
  exact z.seedDeparture k (servicePorts k P) (controllerSend k selector rest)
    (controllerReply k selector fallback) T r a σ v
    (z.checkedFixed k Q rest fallback h selector minimum) row entry minRow

def seedAnswer :=
  let u := z.seedFields k P T
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  HistoryRow (language k) hypotheses (.unary .succ width)
    (cons ((z.seedFrame k P T).form (extend σ) (a.response D))
      ((u.launching k).up.tail 0)) bottom

def seedLaunch
    (v : Admissible hypotheses σ width)
    (result : z.seedResult k P rest fallback T a σ)
    (answer : z.seedAnswer k P rest fallback T a σ) :
    (z.seedFields k P T).Launch k := by
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let u := z.seedFields k P T
  have pop : Template.Standard.Populated (u.launching k) := Template.Standard.populated _ _
  have room := w.sessionRoom k (reserveScreen (receiverPorts k (responsePorts k Q)) k)
  exact (z.seedFrame k P T).withWitness (L := language k) (w.guardedFrame k R)
    room.sets.wide v pop (C := a.response D) result answer

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
