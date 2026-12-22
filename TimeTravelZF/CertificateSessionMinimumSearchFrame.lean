import TimeTravelZF.CertificateSessionMinimumExpressible
import TimeTravelZF.CertificateSessionHistoryStartService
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
set_option maxHeartbeats 350000
set_option maxRecDepth 5000



open AmbientData.FramePack (inputs)


open PathFold.Packed


open Uniform.Fields
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)
def searchPorts (xs : Term 2) := Searches.ports (data C xs (fuel k)) k P
def variablePorts (xs : Term 2) :=
  modePorts k (launchPorts k (servicePorts k (searchPorts k C P xs)) (scan xs))

def fieldsAt (xs : Term 2) := selected k z (variablePorts k C P scan xs)
def channelsAt (xs : Term 2) := channels k (variablePorts k C P scan xs)
def slotAt (xs : Term 2) := (fieldsAt k C P z scan xs).frame k (channelsAt k C P scan xs)

open Expressible (const variableArg)
theorem searchInner : Expressible (fun xs => C.gateSearch.symbol xs (fuel k)) :=
  Expressible.binary _ variableArg (const _)

theorem searchRaw : Expressible (fun xs => (channelsAt k C P scan xs).unary 0) :=
  Expressible.wrap k (searchInner k C).gate

theorem searchTest : Expressible (fun xs => (fieldsAt k C P z scan xs).test) :=
  Expressible.select 1 (const _) (searchRaw k C P scan).gate (const _)

theorem searchAdmission : Expressible (fun xs => (fieldsAt k C P z scan xs).admission) :=
  Expressible.select 1 (searchTest k C P z scan).gate (searchTest k C P z scan).gate (const _)

theorem searchScreen :
    Expressible (fun xs => (fieldsAt k C P z scan xs).screenCode k (channelsAt k C P scan xs)) :=
  Expressible.select 1 (const _) (searchAdmission k C P z scan).gate (searchTest k C P z scan)

def view {j : Nat} (d : Nat) (a b c u v w y r : Term j) (tail : Nat → Term j) : Slot j :=
  ⟨d,(fun | 0 => a | 1 => b | _ => c),
     (fun | 0 => u | 1 => v | 2 => w | i+3 => match i with | 0 => y | 1 => r | j+2 => tail j)⟩

theorem viewFrame {a b c u v w y r : Term 2 → Term 2}
    (d : Nat) (tail : Nat → Term 2)
    (ha : Expressible a) (hb : Expressible b) (hc : Expressible c)
    (hu : Expressible u) (hv : Expressible v) (hw : Expressible w)
    (hy : Expressible y) (hr : Expressible r) :
    Frame (fun xs => view d (a xs) (b xs) (c xs) (u xs) (v xs) (w xs) (y xs) (r xs) tail) := by
  obtain ⟨a',ea⟩ := ha
  obtain ⟨b',eb⟩ := hb
  obtain ⟨c',ec⟩ := hc
  obtain ⟨u',eu⟩ := hu
  obtain ⟨v',ev⟩ := hv
  obtain ⟨w',ew⟩ := hw
  obtain ⟨y',ey⟩ := hy
  obtain ⟨r',er⟩ := hr
  refine ⟨view d a' b' c' u' v' w' y' r' (fun i => lift (tail i)),fun xs => ?_⟩
  unfold Rename.slot view
  congr 1
  · funext i
    match i with
    | 0 => exact ea xs
    | 1 => exact eb xs
    | _+2 => exact ec xs
  · funext i
    match i with
    | 0 => exact eu xs
    | 1 => exact ev xs
    | 2 => exact ew xs
    | 3 => exact ey xs
    | 4 => exact er xs
    | i+5 => exact liftEq _ _

theorem searchFrame (s : Expressible scan) : Frame (slotAt k C P z scan) := by
  have ticket : Expressible (fun xs => C.nextSearch.symbol xs (fuel k)) :=
    Expressible.binary _ variableArg (const _)
  have reply : Expressible (fun xs => C.resumeSearch.symbol xs (fuel k)) :=
    Expressible.binary _ variableArg (const _)
  exact viewFrame (slotAt k C P z scan .zero).arity (fun i => P.unary (i+2))
    s.three ticket.three reply.three (const (Layout.symbol k)) (searchAdmission k C P z scan)
    (searchTest k C P z scan) (searchRaw k C P scan) (searchInner k C)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
