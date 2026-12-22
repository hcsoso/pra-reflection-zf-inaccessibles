import TimeTravelZF.CertificateSessionMinimumSearchFrame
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
set_option maxHeartbeats 50000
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

def sampleAt (xs : Term 2) :=
  z.sample k (servicePorts k (searchPorts k C P xs)) rest fallback orig u (code xs)

def scannerAt (xs : Term 2) :=
  z.candidateScan k (servicePorts k (searchPorts k C P xs)) rest fallback orig u (code xs)

theorem scannerSelect (L : HistoryInduction.Language) (τ : Slots 2 31) (w : Term 2)
    (g : Term 2 → Term 2) (h : Expressible g) (c : Expressible code) :
    Expressible (fun xs => ((Slot.Launch.symbols u).select (combined 29)
      ((Slot.Launch.symbols u).offer (combined 29) L τ w (g xs) (code xs)).test).scan) := by
  let p := fun xs => (Slot.Launch.symbols u).offer (combined 29) L τ w (g xs) (code xs)
  have old : Expressible (fun xs => (p xs).observed) :=
    Expressible.unary (course (Scan.step (rules L).scanner)) c
  have predicted : Expressible (fun xs => (p xs).expected) :=
    Expressible.cons (const w) (Expressible.cons h (const ((Slot.Launch.symbols u).statement (combined 29) τ)))
  have flag : Expressible (fun xs => (p xs).test) :=
    Expressible.binary (equalP (.proj 0) (.proj 1)) old predicted
  let S := (Slot.Launch.symbols u).view (combined 29)
  exact Expressible.guard flag (const (S.code ((Slot.Launch.symbols u).head (combined 29))))
    (const (S.code (combined 29).backup))

theorem scannerOfContext
    (context : Expressible (fun xs => (sampleAt k C P z rest fallback orig u code xs).context))
    (c : Expressible code) :
    Expressible (scannerAt k C P z rest fallback orig u code) :=
  scannerSelect u code (Inaccessible.Induction.language k)
    (Pattern.extend (Pattern.extend (Layout.slotsFor k z.input)))
    LaunchLog.launchWidth _ context c

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
