import TimeTravelZF.CertificateSessionMinimumSeedReal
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



open Template.Bundle (Family front shifted shiftOk)

def firstPorts := responsePorts k (modePorts k (launchPorts k P T.scan))
def firstData :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  w.realData k (fullPorts k Q).guarded (w.guardedFrame k (fullPorts k Q))

def firstVector :=
  shifted ((z.catalogFields k (firstPorts k P T)).startSlots k 0)

def responseAt :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  (z.seedFrame k P T).form (extend σ) (a.response D)

def responseOk (v : Admissible hypotheses σ width) :
    Proof hypotheses (well (.unary .succ width) (z.responseAt k P rest fallback T a σ)) :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  (z.seedFrame k P T).formulaOk (w.guardedFrame k (fullPorts k Q)) v.up _

def answerScope (v : Admissible hypotheses σ width) :=
  ((z.seedFields k P T).launching k).up.push (z.responseOk k P rest fallback T a σ v)

def answerDenial (v : Admissible hypotheses σ width) :
    let G := z.answerScope k P rest fallback T a σ v
    Template.Row hypotheses (.unary .succ width) (G.tail 0)
      (((z.firstData k P T).extension k).deny.atArgs (z.firstVector k P T)) :=
  z.afterSeed k (firstPorts k P T) _ (z.responseOk k P rest fallback T a σ v)


def answerRow (A : Term 2) :=
  HistoryRow (language k) hypotheses (.unary .succ width)
    (cons (z.responseAt k P rest fallback T a σ) (((z.seedFields k P T).launching k).up.tail 0)) A

def answerFrom (v : Admissible hypotheses σ width) (t r : Term 2)
    (ht : Proof hypotheses (expression (.unary .succ width) t))
    (hr : Proof hypotheses (expression (.unary .succ width) r))
    (edge : z.answerRow k P rest fallback T a σ
      ((Family.plain (Δ := hypotheses) (Family.transition k)).atArgs (Template.Bundle.front t (z.firstVector k P T))))
    (legal : z.answerRow k P rest fallback T a σ
      ((Family.plain (Δ := hypotheses) (Family.legalNext k)).atArgs (Template.Bundle.front t (z.firstVector k P T))))
    (saved : z.answerRow k P rest fallback T a σ
      ((z.firstData k P T).atArgs (fun i =>
        Pattern.expr (Template.Bundle.front r (fun j => Template.Bundle.front t (z.firstVector k P T) (Family.skipOld j)))
          (Layout.pattern k i)))) :
    z.seedAnswer k P rest fallback T a σ := by
  let G := z.answerScope k P rest fallback T a σ v
  let w := z.catalogFields k (firstPorts k P T)
  have inputs := shiftOk ((w.startValid k).valid 0)
  let produced := (z.firstData k P T).showExtension (k := k) (L := language k)
    (G.valid 0) inputs ht hr edge legal saved
  exact ((z.answerDenial k P rest fallback T a σ v).history (language k)).apply produced

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
