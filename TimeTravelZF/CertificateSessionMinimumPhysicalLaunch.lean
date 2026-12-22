import TimeTravelZF.CertificateSessionMinimumPhysicalClose
import TimeTravelZF.CertificateSessionMinimumReturnPlan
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


namespace Physical

structure Required (k : Nat) (S : Slot 2) : Prop where
  wide : 7 < S.arity
  fallback : Slot.peak GateCode.fallback < S.arity
  common : Slot.Shared.physicalWidth k (.var (n := 33) 2) (.var 1) (.var 0) < S.arity
  route : Slot.formulaPeak (MinimumRoute.law Mode.baseline k Term.var) < S.arity

def capacity (k : Nat) : Capacity (Required k) := by
  derive_capacity

theorem required (xs : Term 2) (space : (capacity k).width ≤ P.minimumArity) :
    Required k (slotAt k C P z scan xs) :=
  (capacity k).fits _ (Nat.le_trans space (Nat.le_trans
    (Nat.le_trans (Nat.le_max_left _ _) (atLeast k C P scan xs))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))


variable (space : (capacity k).width ≤ P.minimumArity)

def d := (slotAt k C P z (fun _ => .zero) .zero).arity

def forward (h : (capacity k).width ≤ P.minimumArity) :=
  Slot.Shared.outgoing (d k C P z) (required k C P z (fun _ => .zero) .zero h).wide

def backward (h : (capacity k).width ≤ P.minimumArity) :=
  Slot.Shared.incoming k (d k C P z) (required k C P z (fun _ => .zero) .zero h).wide

local notation "outP" => (forward k C P z space)
local notation "inP" => (backward k C P z space)

def minimumRow
    (empty : ∀ j, P.unary (j+6) = .zero)
    (provide : ∀ xs, Instantiates F xs (channelsAt k C P scan xs)
      trialWidth (trialContext k C P z scan outP inP orig xs) (trialSlots k z)) :
    let xs := picked k C P z outP inP R F raw
    z.minimumAt k (servicePorts k (searchPorts k C P xs))
      (controllerSend k (selector k C P z) outP) (controllerReply k (selector k C P z) inP)
      orig (scan xs) (minimum k C P z) := by
  let xs := picked k C P z outP inP R F raw
  let w := fieldsAt k C P z scan xs
  let ch := channelsAt k C P scan xs
  let S := slotAt k C P z scan xs
  let D := processAt k C P z scan outP inP xs
  let B := Slot.shield D (.var 20) (.var 17) baseState.current (launchInput orig) (.var 27)
  let G := (actualLog k C P z scan xs).opened k
  let v := Template.Root.fields (Δ₂ := hypotheses) k Uniform.width z.symbol
  let H := S.trialScope D (frameOK k C P z scan xs) v G B (launchInput orig) (.var 27)
    (requestState orig)
  let pop := S.trialPopulated D (frameOK k C P z scan xs) v G B (launchInput orig) (.var 27)
    (requestState orig)
  have req := required k C P z scan xs space
  have sc := w.screenRoom k (receiverPorts k (responsePorts k (variablePorts k C P scan xs)))
  exact Searches.closePhysical w k ch outP inP (.zero 2) C R F.build raw req.wide req.fallback
    (Nat.le_of_lt req.common) rfl rfl (room k C P z scan xs) req.route sc empty (frameOK k C P z scan xs)
    v.up H pop rfl (installed k C P scan xs) (provide xs).provides

variable (u : Term 2) (code : Term 2 → Term 2)

def launch
    (empty : ∀ j, P.unary (j+6) = .zero)
    (pack : Prepared k C P z outP inP orig F u code) :
    let xs := picked k C P z outP inP R F raw
    let scan := scanning k C P z outP inP orig u code
    Template.HistoryRow (language k) hypotheses (FamilyCode.inner Uniform.width)
      (((actualLog k C P z scan xs).opened k).tail 0) bottom := by
  let xs := picked k C P z outP inP R F raw
  let scan := scanning k C P z outP inP orig u code
  have h := minimumRow k C P z scan orig R F raw space empty pack
  exact z.serviceCandidateRestart k (searchPorts k C P xs) outP inP orig u (code xs)
    (selector k C P z) (minimum k C P z) h

end Physical
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
