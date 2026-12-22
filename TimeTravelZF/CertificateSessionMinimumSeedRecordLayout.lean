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




open AnswerCode.Route.Service (Site ρ relocate)
open AnswerCode.Route.Service.Site (Supply)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)
open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
variable (v : Admissible hypotheses σ width)

def recordLayout : AnswerCode.Route.Compiler.Layout :=
  ⟨language k,true,width,(z.answerScope k P rest fallback T a σ v).tail 0,
    (z.seedFrame k P T).expr (extend σ 0) (Frozen.callAddress (Term.var (n := 30) 0))⟩

def recordSite : Site (z.recordLayout k P rest fallback T a σ v) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let G := z.answerScope k P rest fallback T a σ v
  let t := Frozen.callAddress (Term.var (n := 30) 0)
  have arg := (z.seedFrame k P T).exprOk (w.guardedFrame k (fullPorts k Q)) _ (v.up.valid 0) t
  exact ⟨G,rfl,arg⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
