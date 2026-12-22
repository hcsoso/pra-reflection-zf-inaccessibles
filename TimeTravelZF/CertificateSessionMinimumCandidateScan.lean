import TimeTravelZF.CertificateSessionMinimumSearchScanner
import TimeTravelZF.CertificateSessionMinimumExpressScan
import TimeTravelZF.CertificateSessionHistoryStartSample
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


theorem candidateScan (c : Expressible code) :
    Expressible (scannerAt k C P z rest fallback orig u code) := by
  let x := fun _ : Term 2 => RootCode.guardThree u
  let f := fun xs => (fieldsAt k C P z x xs).test
  let s := fun _ : Term 2 => RootCode.guardThree (RootCode.guardThree u)
  let τ := Pattern.extend (Pattern.extend (Layout.slotsFor k z.input))
  let Γ := Reader.assumptions z k (servicePorts k (searchPorts k C P .zero)) rest fallback orig
  apply scannerOfContext k C P z rest fallback orig u code _ c
  exact Expressible.scanContext k z (channelsAt k C P x) s f τ Γ
    (searchFrame k C P z x (const _)) (searchTest k C P z x) (searchScreen k C P z x)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
