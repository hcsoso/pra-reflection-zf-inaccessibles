import TimeTravelZF.CertificateSessionMinimumSeedAdvance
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
open Dynamic.Session
open Dynamic.Session.Seed (ordinary routeSchema)

variable (τ : Slots 2 6)

private theorem firstChange :
    z.firstVector k P T = Template.Bundle.shifted (z.startSlots k 0) := rfl

def firstInput (D : Dynamic.Session) :
    Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend (z.launchSlots k τ) 0)
      (rise (SeedInput.args D).p)) (z.firstVector k P T 1)) :=
  by
    change Proof hypotheses (.eq (SeedInput.slots k (z.startSlots k) τ 1 20) _)
    rw [(SeedInput.aligned k (z.startSlots k) τ 1).2.1]
    exact SeedInput.alignment (z.startValid k) 1

private def tableFrom (R : Slots 2 4) (S : Slot 2) (D : Dynamic.Session)
    (ok : Admissible hypotheses R width) :
    Proof hypotheses (.eq (S.expr (extend (SeedInput.slots k R τ) 0)
      (rise (SeedInput.args D).table)) (Template.Bundle.shifted (R 0) 3)) :=
  SeedInput.alignment ok 3

def firstTable (D : Dynamic.Session) :
    Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend (z.launchSlots k τ) 0)
      (rise (SeedInput.args D).table)) (z.firstVector k P T 3)) :=
  by
    rw [firstChange]
    exact tableFrom k τ (z.startSlots k) (z.seedFrame k P T) D (z.startValid k)

def firstPrice :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend (z.launchSlots k τ) 0)
      (.unary D.fuel (rise (SeedInput.args D).p))) (z.firstVector k P T 2)) := by
  intro D
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  have e := w.priceAgreement k (frameWidth k) (channels k Q)
    (extend (z.launchSlots k τ) 0) (rise (SeedInput.args D).p)
  refine e.symmEq.eqTrans ?_
  change Proof hypotheses (.eq (Layout.priced k (SeedInput.slots k (z.startSlots k) τ 1 20)) _)
  rw [(SeedInput.aligned k (z.startSlots k) τ 1).2.1]
  exact SeedInput.alignment (z.startValid k) 2

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
