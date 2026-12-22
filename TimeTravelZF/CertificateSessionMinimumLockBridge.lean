import TimeTravelZF.CertificateSessionMinimumLockSimple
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
set_option maxRecDepth 1600
set_option pp.maxSteps 60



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


def protectedScan := scannerAt k C P z rest fallback orig u (secure k C P z u code τ Γ seed)

def pairedSymbols (xs : Term 2) :=
  let Q := servicePorts k (searchPorts k C P xs)
  proposalSymbols k Q z rest fallback orig u (originalCode k Q z u τ Γ (code xs) (seed xs))

theorem pairedScan (xs : Term 2) :
    (pairedSymbols k C P z rest fallback orig u code τ Γ seed xs).scan =
      protectedScan k C P z rest fallback orig u code τ Γ seed xs := rfl

def checkedSeed (xs : Term 2) (v : Template.Standard.Admissible Uniform.hypotheses τ firstWidth) :=
  simple k (servicePorts k (searchPorts k C P xs)) z rest fallback orig u τ Γ (code xs) (seed xs) v

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
