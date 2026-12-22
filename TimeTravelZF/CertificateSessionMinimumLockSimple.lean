import TimeTravelZF.CertificateSessionMinimumLockPort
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



def proposalSymbols (r : Term 2) :=
  (Slot.Launch.symbols u).select (combined 29) (z.sample k P rest fallback orig u r).test

def originalCode (r t : Term 2) :=
  protectedCode (Reader.fields z k P) k (Reader.frame k P)
    (Slot.Launch.symbols u) (combined 29) r τ Γ t

def simple (r t : Term 2) (v : Template.Standard.Admissible Uniform.hypotheses τ firstWidth) :
    let T := proposalSymbols k P z rest fallback orig u (originalCode k P z u τ Γ r t)
    Template.HistoryRow (Inaccessible.Induction.language k) Uniform.hypotheses firstWidth
      (LaunchLog.seedStack (Reader.fields z k P) k (Reader.frame k P) τ Γ
        (RootCode.guardThree T.scan))
      (T.statement (combined 29) τ) := by
  let w := Reader.fields z k P
  let ch := Reader.frame k P
  let T := proposalSymbols k P z rest fallback orig u (originalCode k P z u τ Γ r t)
  have ok : (LaunchLog.frameAt w k ch (RootCode.guardThree T.scan)).Good Uniform.hypotheses :=
    w.guardedFrame k { fullPorts k (responsePorts k (probePorts k P)) with scan := T.scan }
  exact LaunchLog.firstLocked w k ch (Slot.Launch.symbols u) (combined 29)
    (Reader.slots z k P) (Reader.assumptions z k P rest fallback orig) r τ Γ t v ok

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
