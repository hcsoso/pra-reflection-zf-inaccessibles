import TimeTravelZF.CertificateSessionMinimumContextBatch
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed.Vector (pack programFor)
open Uniform.Fields (ordinaryCode)
open Uniform.Fields.Searches (Installed data)
open ScannerCode (fixedP)
open Pattern (Slots)
variable {m n : Nat} {Δ : List (Formula 2)} {xs : Term 2}
set_option maxHeartbeats 550000
set_option maxRecDepth 5000



open AmbientData.FramePack (inputs)


open PathFold.Packed


open Uniform.Fields
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)

open Slot.Launch (symbols combined)
open Expressible (const)
variable (rest fallback : Program 3) (orig : Term 29) (u : Term 2) (code : Term 2 → Term 2)


open LaunchLog (firstWidth protectedCode)
variable (τ : Slots 2 31) (Γ : List (Formula 31)) (seed : Term 2 → Term 2)


namespace ContextCode
open Uniform (hypotheses)
open LaunchLog (initial stackAt seedStack launchWidth)
open Template.Standard (Admissible)

def ports (xs : Term 2) := servicePorts k (searchPorts k C P xs)
def first (xs : Term 2) :=
  let Q := ports k C P xs
  seedStack (Reader.fields z k Q) k (Reader.frame k Q) τ Γ (LaunchLog.initial (Slot.Launch.symbols u))

def returning (xs : Term 2) :=
  let Q := ports k C P xs
  stackAt (Reader.fields z k Q) k (Reader.frame k Q) (Reader.slots z k Q)
    (Reader.assumptions z k Q rest fallback orig) (LaunchLog.initial (Slot.Launch.symbols u))

theorem firstExpr : Expressible (first k C P z u τ Γ) := by
  let x := fun _ : Term 2 => RootCode.guardThree u
  let f := fun xs => (fieldsAt k C P z x xs).test
  let s := fun _ : Term 2 => RootCode.guardThree (RootCode.guardThree u)
  exact Expressible.firstContext k z (channelsAt k C P x) s f τ Γ
    (searchFrame k C P z x (const _)) (searchTest k C P z x) (searchScreen k C P z x)

theorem returnExpr : Expressible (returning k C P z rest fallback orig u) := by
  let x := fun _ : Term 2 => RootCode.guardThree u
  let f := fun xs => (fieldsAt k C P z x xs).test
  let s := fun _ : Term 2 => RootCode.guardThree (RootCode.guardThree u)
  let ν := Pattern.extend (Pattern.extend (Layout.slotsFor k z.input))
  let Λ := Reader.assumptions z k (ports k C P .zero) rest fallback orig
  exact Expressible.scanContext k z (channelsAt k C P x) s f ν Λ
    (searchFrame k C P z x (const _)) (searchTest k C P z x) (searchScreen k C P z x)

def firstOk (v : Admissible hypotheses τ firstWidth) (xs : Term 2) :
    Proof hypotheses (envOk firstWidth (first k C P z u τ Γ xs)) := by
  let Q := ports k C P xs
  let w := Reader.fields z k Q
  let ch := Reader.frame k Q
  let s := LaunchLog.initial (Slot.Launch.symbols u)
  let S := LaunchLog.frameAt w k ch s
  let G := LaunchLog.seedBase w k ch s
  have h := (S.stack (Reader.good z k Q u) v G Γ).valid 0
  rw [S.stackEq (Reader.good z k Q u) v G Γ] at h
  exact h

def returnOk (xs : Term 2) :
    Proof hypotheses (envOk launchWidth (returning k C P z rest fallback orig u xs)) := by
  let Q := ports k C P xs
  have h := (Reader.scope z k Q rest fallback orig u).valid 0
  rw [Reader.scopeEq] at h
  exact h

end ContextCode
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
