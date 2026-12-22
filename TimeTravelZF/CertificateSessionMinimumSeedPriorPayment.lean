import TimeTravelZF.CertificateSessionMinimumSeedPriorStatic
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


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open History History.Generate Command.Launch
open TreeScan.Travel.Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Dynamic.Session.PriceFloor (priceRow)

def proved (z : Fields) (k : Nat) (P : Ports) (T : Symbols) :=
  (z.seedFrame k P T).form (logSlots z k) (Stored.valid (InitialProof.test k) (.var 0))

theorem sameLog :
    Pattern.form (SeedInput.afterBind z k)
      (Stored.valid (InitialProof.test k) (SeedInput.oldLog k)) =
    Pattern.form (logSlots z k) (Stored.valid (InitialProof.test k) (.var 0)) := by
  unfold Stored.valid
  rw [InitialProof.readTest,InitialProof.readTest]
  have e : Pattern.expr (extend (SeedInput.afterBind z k) 0) (rise (SeedInput.oldLog k)) =
      logSlots z k 1 0 := (Template.Standard.underExpr (SeedInput.afterBind z k) 0
        (SeedInput.oldLog k)).trans (Template.Standard.underExpr (SeedInput.withFormula z k) 1
          (SeedInput.oldLog k)).symm
  let F := fun x : Term 2 => appCode (.numeral 2) (.numeral (program Lists.member))
    (cons x (cons (cons .zero (.numeral 0)) .zero))
  change cons _ (arrow (equals (F (Pattern.expr (extend (SeedInput.afterBind z k) 0) (rise (SeedInput.oldLog k)))) _) _) = cons _ (arrow (equals (F _) _) _)
  rw [e]
  rfl

def payment (G : Template.Ambient hypotheses (.unary .succ width)) :
    Row hypotheses (.unary .succ width) (G.tail 0)
      (Pattern.form (SeedInput.afterBind z k) (Internal.lower (.var 2) (.numeral 35))) :=
  priceRow k (G.valid 0) ((SeedInput.afterValid z k).valid 0 1) (.var 0) (.var 1)

def charged (j : Nat) (G : Template.Ambient hypotheses (.unary .succ width)) :
    HistoryRow (language (j+1)) hypotheses (.unary .succ width) (G.tail 0)
      (proved z (j+1) P T) := by
  let rule := Template.Standard.applyFixed (SeedInput.afterValid z (j+1)) G
    (InitialProof.conclusion j)
  let Q := firstPorts (j+1) P T
  let w := z.catalogFields (j+1) Q
  let room := w.screenRoom (j+1) (receiverPorts (j+1) Q)
  have h : HistoryRow (language (j+1)) hypotheses (.unary .succ width) (G.tail 0)
      (Pattern.form (SeedInput.afterBind z (j+1))
        (Stored.valid (InitialProof.test (j+1)) (SeedInput.oldLog (j+1)))) :=
    HistoryRow.apply (rule.history _) ((payment z (j+1) G).history _)
  rw [sameLog] at h
  exact h.cast ((z.seedFrame (j+1) P T).staticForm _ _ (fits (j+1) room))

end SeedPrior

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
