import TimeTravelZF.CertificateSessionHistoryStartProposed
import TimeTravelZF.CertificateSessionHistoryStartInstance

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 350000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Pattern (eval)
open Stopping (two)
open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Transfer.Funded (Model)
open LaunchLog (frameAt baseAt stackAt initial reads)
open Slot.Launch.Instance (condition)
variable {l : Nat} {A : Signed.Formula}

namespace Reader

def fields := selected k z (probePorts k P)
def frame := channels k (probePorts k P)
def session := (fields z k P).screenedService k (frame k P) rest fallback (.zero 2)
def slots := extend (extend (Layout.slotsFor k (fields z k P).input))

def assumptions :=
  let D := session z k P rest fallback
  let x := launchInput orig
  let B := Slot.shield D (.var 20) (.var 17) baseState.current x (.var 27)
  Slot.stalled D B x (.var 27) (requestState orig)

def size := LaunchLog.launchWidth

def valid : Template.Standard.Admissible hypotheses (slots z k P) size :=
  (Template.Root.fields k width (fields z k P).symbol).up.up

def good : (frameAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan))).Good hypotheses :=
  let origPorts := fullPorts k (responsePorts k (probePorts k P))
  (fields z k P).guardedFrame k { origPorts with scan := RootCode.guardThree scan }

def scope :=
  let S := frameAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan))
  let base := baseAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan))
  S.stack (good z k P scan) (valid z k P) base (assumptions z k P rest fallback orig)

theorem scopeEq :
    (scope z k P rest fallback orig scan).tail 0 =
    stackAt (fields z k P) k (frame k P) (slots z k P)
      (assumptions z k P rest fallback orig) (LaunchLog.initial (Slot.Launch.symbols scan)) :=
  (frameAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan))).stackEq
    (good z k P scan) (valid z k P) (baseAt (fields z k P) k (frame k P) (LaunchLog.initial (Slot.Launch.symbols scan)))
    (assumptions z k P rest fallback orig)

variable (M : Model) (init : Program 1) (policy : Program 3) (bound : A.arity ≤ l)
variable (cat : M.catalogue = Volume.bodies (Matrix.book A bound))

def physical (minor : Term 2) :=
  reads (Stopping.two l A.code) (language k) size ((scope z k P rest fallback orig scan).tail 0)
    (condition 29 M k init policy A bound (slots z k P)) minor

def build (minor : Term 2) :=
  Slot.Launch.Instance.code 29 M k init policy A bound cat (slots z k P)
    (valid z k P) (scope z k P rest fallback orig scan) minor

theorem accepted (minor : Term 2)
    (scanner : Pattern.eval (Stopping.two l A.code) scan = program (Volume.controller k A bound))
    (menu : physical z k P rest fallback orig scan M init policy bound minor)
    (builder : Pattern.eval (Stopping.two l A.code) code =
      Pattern.eval (Stopping.two l A.code) (build z k P rest fallback orig scan M init policy bound cat minor)) :
    let h := z.sample k P rest fallback orig scan code
    Pattern.eval (Stopping.two l A.code) h.observed = Pattern.eval (Stopping.two l A.code) h.expected := by
  have checked := Slot.Launch.correct M k init policy bound cat
    (Slot.Launch.Instance.fits 29 M k init policy A bound)
    (Slot.Launch.Instance.good 29 M k init policy A bound)
    (slots z k P) (valid z k P) (scope z k P rest fallback orig scan) scan code minor scanner menu builder
  dsimp only at checked
  rw [scopeEq] at checked
  exact checked

theorem scannerExact (minor : Term 2)
    (scanner : Pattern.eval (Stopping.two l A.code) scan = program (Volume.controller k A bound))
    (menu : physical z k P rest fallback orig scan M init policy bound minor)
    (builder : Pattern.eval (Stopping.two l A.code) code =
      Pattern.eval (Stopping.two l A.code) (build z k P rest fallback orig scan M init policy bound cat minor)) :
    Pattern.eval (Stopping.two l A.code) (z.candidatePorts k P rest fallback orig scan code).scan =
      program (Volume.controller k A bound) :=
  z.exactCandidate k P rest fallback orig scan code scanner
    (accepted z k P rest fallback orig scan code M init policy bound cat minor scanner menu builder)

end Reader
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
