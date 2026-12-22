import TimeTravelZF.CertificateSessionMinimumLockExpress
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
set_option maxHeartbeats 90000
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

def secure (xs : Term 2) :=
  let x := fun _ : Term 2 => Term.zero (n := 2)
  protectedCode (fieldsAt k C P z x xs) k (channelsAt k C P x xs)
    (Slot.Launch.symbols u) (combined 29) (code xs) τ Γ (seed xs)

theorem secureExpr (c : Expressible code) (a : Expressible seed) :
    Expressible (secure k C P z u code τ Γ seed) := by
  let x := fun _ : Term 2 => RootCode.guardThree u
  let f := fun xs => (fieldsAt k C P z x xs).test
  let s := fun _ : Term 2 => RootCode.guardThree (RootCode.guardThree u)
  let L := Inaccessible.Induction.language k
  let g := fun xs => LaunchLog.seedStack (fieldsAt k C P z x xs) k (channelsAt k C P x xs) τ Γ (s xs)
  have h : Expressible g := Expressible.firstContext k z (channelsAt k C P x) s f τ Γ
    (searchFrame k C P z x (const _)) (searchTest k C P z x) (searchScreen k C P z x)
  let p := fun xs => (Slot.Launch.symbols u).offer (combined 29) L τ firstWidth (g xs) (seed xs)
  have old : Expressible (fun xs => (p xs).observed) :=
    Expressible.unary (course (Scan.step (rules L).scanner)) a
  have predicted : Expressible (fun xs => (p xs).expected) :=
    Expressible.cons (const firstWidth) (Expressible.cons h (const ((Slot.Launch.symbols u).statement (combined 29) τ)))
  have flag : Expressible (fun xs => (p xs).test) :=
    Expressible.binary (equalP (.proj 0) (.proj 1)) old predicted
  exact Expressible.guard flag c (const (dummy L 2).code)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
