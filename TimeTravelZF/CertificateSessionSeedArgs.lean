import TimeTravelZF.CertificateSessionSeedChecked
import TimeTravelZF.CertificateSessionHistoryStartService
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
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

structure SeedArgs where
  p : Term 29
  labels : Term 29
  base : Term 29
  aux : Term 29
  table : Term 29
  word : Term 29
  src : History.Row 29

namespace SeedArgs
variable (a : SeedArgs)

def input := Restart.payload a.p a.src a.labels (TreeScan.Travel.pair a.base a.aux)
def guard (D : Dynamic.Session) :=
  Slot.seedGuard D (Slot.trialReady D a.p a.labels a.src) a.input a.table

def opened (D : Dynamic.Session) :=
  Dynamic.Session.Seed.opened D a.p a.src a.labels a.base a.aux a.table a.word

def response (D : Dynamic.Session) :=
  Slot.freeResult D a.p a.labels a.base a.aux a.table a.src

def context (D : Dynamic.Session) := Slot.seedStalled D (a.guard D) a.input a.table

end SeedArgs

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)

def seedRun (s : Term 2) (cmd : Program 2) :=
  let Q := modePorts k (launchPorts k P s)
  let w := selected k z Q
  let ch := channels k Q
  w.screenedService k ch rest fallback cmd

def seedContext := a.context (z.seedRun k P rest fallback .zero (.zero 2))

def seedScanner :=
  let τ := extend (extend σ)
  let w := selected k z (probePorts k P)
  HistoryRow (language k) hypotheses (.unary .succ (.unary .succ width))
    (seedStack w k (channels k (probePorts k P)) τ (z.seedContext k P rest fallback a)
      (RootCode.guardThree T.scan)) (T.statement (combined 29) τ)

def seedFields :=
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let ch := channels k Q
  (w.withJournal k ch).screenedJournal k ch

def seedFrame :=
  let Q := modePorts k (launchPorts k P T.scan)
  (selected k z Q).frame k (channels k Q)

def seedEntry :=
  let u := z.seedFields k P T
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  HistoryRow (language k) hypotheses width ((u.launching k).tail 0)
    ((z.seedFrame k P T).form σ (a.opened D))

def seedMinimum (v : Admissible hypotheses σ width) (cmd : Program 2) :=
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let S := z.seedFrame k P T
  let G := (z.seedFields k P T).launching k
  let H := S.seedScope D (w.guardedFrame k R) v G (a.guard D) a.input
  HistoryRow (language k) hypotheses (.unary .succ width) (H.tail 0)
    (S.form (extend σ) (minimumLaw D cmd 30))

def seedResult :=
  let u := z.seedFields k P T
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  HistoryRow (language k) hypotheses width ((u.launching k).tail 0)
    ((z.seedFrame k P T).form σ (.ex (a.response D)))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
