import TimeTravelZF.CertificateSessionMinimumSeedRecordLayout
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
open Template (Row pairMove)
open TreeScan.Travel (mem)
open Walk (Action)

def recordBegin :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let S := z.seedFrame k P T
  let q := w.ordinaryAtFrame k (fullPorts k Q).guarded
  z.answerRow k P rest fallback T a σ
    (logFormula S (extend σ) (rise a.base) q answerBody) ×
  z.answerRow k P rest fallback T a σ
    (S.form (extend σ) (solvent q (rise a.base)))

def recordOrigin :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let S := z.seedFrame k P T
  let q := w.ordinaryAtFrame k (fullPorts k Q).guarded
  let G := (z.seedFields k P T).launching k
  HistoryRow (language k) hypotheses width (G.tail 0)
    (logFormula S σ a.base q answerBody) ×
  HistoryRow (language k) hypotheses width (G.tail 0)
    (S.form σ (solvent q a.base))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
