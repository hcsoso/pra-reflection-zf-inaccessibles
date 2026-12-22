import TimeTravelZF.CertificateSessionMinimumSeedPriorSites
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



def emptyRule {S : Slot 2} (gt : 3 < S.arity) (q : Program 1) :
    Procedure S [] (Stored.valid (test q) (Term.zero (n := 1))) := by
  unfold Stored.valid rise
  rw [Term.rename_zero]
  refine .allIntro (.impIntro (.impElim (.small gt (.impIntro (.absurd (.logical (.premise .zero))))) ?_))
  let F := (mem (.zero : Term 2) (.var 0)).neg
  have b : formulaPeak F < 4 := by decide
  have h : Procedure S [mem (.zero : Term 2) (.var 0)] (F.subst Term.var) :=
    .fixed Term.var (Grid.nilFalse (.var 0)) (Nat.lt_of_lt_of_le b gt)
  rw [Formula.subst_var] at h
  exact .impElim h (.logical (.premise .zero))

end SeedPrior

def priorZero :
    z.answerRow 0 P rest fallback T a (z.physicalSlots 0) (SeedPrior.recognized z 0 P T) := by
  let Q := firstPorts 0 P T
  let w := z.catalogFields 0 Q
  let G := z.answerScope 0 P rest fallback T a (z.physicalSlots 0) (z.physicalValid 0)
  let room := w.sessionRoom 0 (reserveScreen (receiverPorts 0 Q) 0)
  let rule := SeedPrior.emptyRule room.sets.toSeedRoom.wide (SeedPrior.gate z 0 P T)
  let r := rule.run (w.guardedFrame 0 (fullPorts 0 Q)) (SeedPrior.logOk z 0) G
  exact r.history (language 0)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
