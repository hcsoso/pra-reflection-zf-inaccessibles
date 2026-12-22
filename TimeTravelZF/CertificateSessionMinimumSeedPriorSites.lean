import TimeTravelZF.CertificateSessionMinimumSeedPriorObserved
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

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)




open AnswerCode.Route.Service (Site ρ relocate)
open AnswerCode.Route.Service.Site (Supply)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)
open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
variable (v : Admissible hypotheses σ width)

open JournalExtension
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open FamilyCode (presence)
open Slot (formulaPeak)
open TreeScan.Travel (mem)
open Template (Row pairMove)
open Inaccessible.Induction (Stored.valid Stored.check)
open ClaimCode.Path (shiftEnv)
open Template (extendShift)
open ClaimCode.Path.ArithmeticRead (directValid)

namespace SeedPrior
variable {w g m p y : Term 2}


open Inaccessible.Induction
open TreeScan.Travel.Inputs TreeScan.Travel.Inputs.Archive
open TreeScan TreeScan.Travel
open Dynamic.Session (searchSchema searchSmall searchLog)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites


def gather {S : Slot 2} (room : SeedRoom k S) (q : Program 1) :
    Procedure S [] (.imp (oldSites q (.var (n := 1) 0)) (Stored.valid (test q) (.var 0))) := by
  let log := Term.var (n := 1) 0
  unfold Stored.valid
  rw [freshCheck]
  refine .impIntro (.allIntro (.impIntro ?_))
  let Γ := mem (rise log) (.var 0) :: [(oldSites q log).weaken]
  have h : Procedure S Γ (mem (rise log) (.var 0)) := .logical (.premise .zero)
  have e : (oldSites q log).weaken = oldSites q (rise log) := by
    simp only [oldSites,Entries.allAt,Inputs.passes,Inputs.bad,Travel.size,Travel.pair,
      Formula.weaken,Formula.rename,Term.rename_binary,Term.rename_unary,Term.rename_zero,rise]
  have l : Procedure S Γ (oldSites q (rise log)) := e ▸
    (show Procedure S Γ (oldSites q log).weaken from .logical (.premise (.succ .zero)))
  have a := searchLog (Nat.lt_of_lt_of_le searchSmall room.wide) h
  exact Entries.Variable.readSlot room (oldTest q) (rise log) .zero _ (.var 0)
    l a.conjLeft a.conjRight

def sitesAt (z : Fields) (k : Nat) (P : Ports) (T : Symbols) :=
  (z.seedFrame k P T).form (logSlots z k) (oldSites (gate z k P T) (.var 0))


end SeedPrior

def priorObserved
    (h : z.answerRow k P rest fallback T a (z.physicalSlots k) (SeedPrior.sitesAt z k P T)) :
    z.answerRow k P rest fallback T a (z.physicalSlots k) (SeedPrior.recognized z k P T) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let G := z.answerScope k P rest fallback T a (z.physicalSlots k) (z.physicalValid k)
  let room := w.sessionRoom k (reserveScreen (receiverPorts k Q) k)
  let rule := SeedPrior.gather k room.sets.toSeedRoom (SeedPrior.gate z k P T)
  let r := rule.run (w.guardedFrame k (fullPorts k Q)) (SeedPrior.logOk z k) G
  exact HistoryRow.apply (r.history (language k)) h

def bookOfSites
    (h : z.answerRow k P rest fallback T a (z.physicalSlots k) (SeedPrior.sitesAt z k P T)) :
    z.answerRow k P rest fallback T a (z.physicalSlots k)
      (book (SeedInput.oldBook z k) (z.seedGuard k P T (z.physicalSlots k)) answerBody) := by
  let G := z.answerScope k P rest fallback T a (z.physicalSlots k) (z.physicalValid k)
  exact SeedPrior.close z k P T (G.valid 0) (z.priorObserved k P rest fallback T a h)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
