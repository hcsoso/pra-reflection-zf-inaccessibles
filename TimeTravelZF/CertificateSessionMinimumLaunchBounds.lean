import TimeTravelZF.CertificateSessionMinimumTrialContext
import TimeTravelZF.CertificateSessionMinimumCandidateScan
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

structure Required (k : Nat) (rest back : Program 3) (S : Slot 2) : Prop where
  wide : 7 < S.arity
  fallback : Slot.peak GateCode.fallback < S.arity
  common : Slot.Shared.controllerWidth k (.var (n := 33) 2) (.var 1) (.var 0) rest back < S.arity
  route : Slot.formulaPeak (MinimumRoute.law Mode.baseline k Term.var) < S.arity

def capacity (k : Nat) (rest back : Program 3) : Capacity (Required k rest back) := by
  derive_capacity

theorem atLeast (xs : Term 2) :
    (searchPorts k C P xs).minimumArity ≤ (channelsAt k C P scan xs).minimumArity := by
  let Q := searchPorts k C P xs
  have a := Nat.le_max_left Q.minimumArity (serviceWidth k)
  have b := Nat.le_trans a (Nat.le_max_left _ (Slot.stallCapacity k 29).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (Slot.formulaPeak (FifthMode.law k Term.var) + 1))
  have d := Nat.le_trans c (Nat.le_max_left _ (responseCapacity k).width)
  have e := Nat.le_trans d (Nat.le_max_left _ (Slot.formulaPeak (catalogLaw k) + 1))
  have f := Nat.le_trans e (Nat.le_max_left _ (screenCapacity k).width)
  exact Nat.le_trans f (Nat.le_max_left _ (sessionCapacity k).width)

theorem installed (xs : Term 2) :
    Installed k (channelsAt k C P scan xs) (data C xs (fuel k)) :=
  ⟨rfl,rfl,rfl,rfl,Nat.le_trans (Nat.le_max_right _ _) (atLeast k C P scan xs)⟩

theorem required (xs : Term 2) (space : (capacity k rest back).width ≤ P.minimumArity) :
    Required k rest back (slotAt k C P z scan xs) :=
  (capacity k rest back).fits _ (Nat.le_trans space (Nat.le_trans
    (Nat.le_trans (Nat.le_max_left _ _) (atLeast k C P scan xs))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))

theorem room (xs : Term 2) : BranchRoom k (slotAt k C P z scan xs) := by
  let Q := launchPorts k (servicePorts k (searchPorts k C P xs)) (scan xs)
  have h : serviceWidth k ≤ Q.minimumArity := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  exact ((serviceCapacity k).fits _ (z.serviceRoom k Q h)).left.issue.toBranchRoom

def selector :=
  let w := fieldsAt k C P z (fun _ => .zero) .zero
  let ch := channelsAt k C P (fun _ => .zero) .zero
  (w.bind k ch).replies k (frameWidth k)

def minimum :=
  let w := fieldsAt k C P z (fun _ => .zero) .zero
  let ch := channelsAt k C P (fun _ => .zero) .zero
  MinimumBody.Legacy.binary ((w.bind k ch).tickets k (frameWidth k))

def picked (R : Program 2) (F : OpenData 33) (raw : Term 2) :=
  let w := fieldsAt k C P z (fun _ => .zero) .zero
  let ch := channelsAt k C P (fun _ => .zero) .zero
  Searches.listFor w k ch rest back (.zero 2) C R F.build raw

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
