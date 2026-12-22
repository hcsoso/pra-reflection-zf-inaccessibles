import TimeTravelZF.CertificateSessionMinimumSeedPair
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
set_option maxHeartbeats 100000
set_option maxRecDepth 2200
set_option pp.maxSteps 70


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Uniform.Fields.Searches (Installed data)
variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)
variable (rest back : Program 3) (orig : Term 29)


open Inaccessible.Induction (language)

variable (R : Program 2) (F : OpenData 33) (raw : Term 2)


namespace Physical


namespace Setup
variable (b : Setup) (a : SeedArgs) (σ : Slots 2 29) (seed : Term 2 → Term 2)
variable (v : Admissible hypotheses σ Uniform.width)
variable (H : OpenData 33)


def proveMinimum (T : Term 2 → Slot.Launch.Symbols)
    (h : SeedTemplate b.k b.C b.ports b.z (fun xs => (T xs).scan) b.rest b.back H a σ v)
    (xs : Term 2) (accepted : Proof hypotheses (b.acceptedAt H xs)) :
    b.z.seedMinimum b.k (b.seedPorts xs) b.readerSend b.readerReply (T xs)
      a σ v (minimum b.k b.C b.ports b.z) := by
  let scan := fun x => (T x).scan
  let w := fieldsAt b.k b.C b.ports b.z scan xs
  let ch := channelsAt b.k b.C b.ports scan xs
  let S := slotAt b.k b.C b.ports b.z scan xs
  let D := processAt b.k b.C b.ports b.z scan b.rest b.back xs
  let G := (actualLog b.k b.C b.ports b.z scan xs).launching b.k
  let ok := frameOK b.k b.C b.ports b.z scan xs
  let E := S.seedScope D ok v G (a.guard D) a.input
  let pop := S.seedPopulated D ok v G (a.guard D) a.input
  have req := required b.k b.C b.ports b.z scan xs b.space
  have sc := w.screenRoom b.k (receiverPorts b.k (responsePorts b.k
    (variablePorts b.k b.C b.ports scan xs)))
  exact Searches.closeAccepted w b.k ch b.rest b.back (.zero 2) b.C b.restart H.build xs
    accepted req.wide req.fallback (Nat.le_of_lt req.common) rfl rfl
    (room b.k b.C b.ports b.z scan xs) req.route sc (fun _ => rfl) ok
    v.up E pop rfl (installed b.k b.C b.ports scan xs) (h xs).provides

def firstMinimum (V : OpenData 33) (h : b.seedValid a σ seed v H) :
    (b.screened H).minimumAtSeed a σ seed V v :=
  b.proveMinimum a σ v H (b.seedSymbols a σ seed) h _ (b.retained H V)

end Setup
end Physical
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
