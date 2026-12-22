import TimeTravelZF.CertificateSessionMinimumLaunchBounds
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Uniform (hypotheses width)
open Uniform.Fields
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Template (Ambient)
open Template.Standard (Admissible)
open Pattern (Slots extend)
set_option maxHeartbeats 650000
set_option maxRecDepth 8000


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Uniform.Fields.Searches (Installed data)
variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)
variable (rest back : Program 3) (orig : Term 29)


open Inaccessible.Induction (language)

variable (R : Program 2) (F : OpenData 33) (raw : Term 2)

def minimumRow
    (empty : ∀ j, P.unary (j+6) = .zero)
    (space : (capacity k rest back).width ≤ P.minimumArity)
    (provide : ∀ xs, Instantiates F xs (channelsAt k C P scan xs)
      trialWidth (trialContext k C P z scan rest back orig xs) (trialSlots k z)) :
    let xs := picked k C P z rest back R F raw
    z.minimumAt k (servicePorts k (searchPorts k C P xs))
      (controllerSend k (selector k C P z) rest) (controllerReply k (selector k C P z) back)
      orig (scan xs) (minimum k C P z) := by
  let xs := picked k C P z rest back R F raw
  let w := fieldsAt k C P z scan xs
  let ch := channelsAt k C P scan xs
  let S := slotAt k C P z scan xs
  let D := processAt k C P z scan rest back xs
  let B := Slot.shield D (.var 20) (.var 17) baseState.current (launchInput orig) (.var 27)
  let G := (actualLog k C P z scan xs).opened k
  let v := Template.Root.fields (Δ₂ := hypotheses) k Uniform.width z.symbol
  let H := S.trialScope D (frameOK k C P z scan xs) v G B (launchInput orig) (.var 27)
    (requestState orig)
  let pop := S.trialPopulated D (frameOK k C P z scan xs) v G B (launchInput orig) (.var 27)
    (requestState orig)
  have req := required k C P z scan rest back xs space
  have sc := w.screenRoom k (receiverPorts k (responsePorts k (variablePorts k C P scan xs)))
  exact Searches.close w k ch rest back (.zero 2) C R F.build raw req.wide req.fallback
    (Nat.le_of_lt req.common) (room k C P z scan xs) req.route sc empty (frameOK k C P z scan xs)
    v.up H pop rfl (installed k C P scan xs) (provide xs).provides

variable (u : Term 2) (code : Term 2 → Term 2)

def scanning :=
  scannerAt k C P z (controllerSend k (selector k C P z) rest)
    (controllerReply k (selector k C P z) back) orig u code

def Prepared :=
  ∀ xs, Instantiates F xs (channelsAt k C P (scanning k C P z rest back orig u code) xs)
    trialWidth (trialContext k C P z (scanning k C P z rest back orig u code) rest back orig xs)
    (trialSlots k z)

theorem prepare (e : Expressible code) :
    ∃ F, Prepared k C P z rest back orig F u code :=
  template k C P z _ rest back orig (candidateScan k C P z _ _ orig u code e)

def launch
    (empty : ∀ j, P.unary (j+6) = .zero)
    (space : (capacity k rest back).width ≤ P.minimumArity)
    (pack : Prepared k C P z rest back orig F u code) :
    let xs := picked k C P z rest back R F raw
    let scan := scanning k C P z rest back orig u code
    Template.HistoryRow (language k) hypotheses (FamilyCode.inner Uniform.width)
      (((actualLog k C P z scan xs).opened k).tail 0) bottom := by
  let xs := picked k C P z rest back R F raw
  let scan := scanning k C P z rest back orig u code
  have h := minimumRow k C P z scan rest back orig R F raw empty space pack
  exact z.serviceCandidateRestart k (searchPorts k C P xs) rest back orig u (code xs)
    (selector k C P z) (minimum k C P z) h

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
