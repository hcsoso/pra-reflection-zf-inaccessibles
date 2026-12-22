import TimeTravelZF.CertificateSessionMinimumSeedFieldInstall
import TimeTravelZF.CertificateSessionMinimumSeedPriorRows
import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseReduction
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
set_option maxHeartbeats 2700000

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

namespace LaunchBase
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

open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Ambient)
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth

open Dynamic Dynamic.Session Dynamic.Session.Seed
open Loaded.ArithmeticSeed
open TreeScan.Travel.Reindex (emptyFrame)

open SeedInput (withFormula withFormulaOk)

open TreeScan.Travel.Funding (depth demand)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
open Stopping Script.Scan
open History
open SourceProgram.Checked.NumeralOrder (bound)
open SourceProgram.Checked.AllowanceRead (call)
open Admission.Verify.Ceiling (callEq partAt chain)
open Loaded.Permit.Collect.Shared.Reentry (variableSite)

open TreeScan.Travel.Agreement (WidthScan.valid)
open SeedInput (site)
open Inaccessible.Deduction.Permanent.Merge


def fieldArgument : Term 4 := size (Env.obj (Loaded.field 11 emptyFrame))

def widthAt (G : Ambient hypotheses width) :
    Row hypotheses width (G.tail 0)
      (Pattern.form (withFormula z k) (BaseProof.fieldScope (.var 0))) := by
  have t := Pattern.exprProof _ ((withFormulaOk z k).valid 0) fieldArgument
  exact SeedDenotation.FieldWidth.actualRow (G.valid 0) t

def mounted (G : Ambient hypotheses width) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (Pattern.form (withFormula z k) ((BaseProof.items k).subst (baseVector k))) := by
  let law := BaseProof.fieldLaw k (BaseProof.priorRows k (.var 2) (.var 1) (.var 3))
  let rule := Template.Standard.applyFixed (withFormulaOk z k) G law
  exact (((rule.history (language k)).apply ((SeedLaunch.paid z k G).history _)).apply
    ((widthAt z k G).history _)).apply (SeedLaunch.chargedField z k G)

theorem itemsAt (f : Program 1) :
    (BaseProof.items k).subst (rehead k f) = arithmetic k f := by
  rw [BaseProof.itemsSub]
  unfold arithmetic headerOf
  rw [← contextRehead]
  rfl

def rowsAt (w : Fields) (G : Ambient hypotheses width)
    (cap : Slot.formulaPeak (BaseProof.items k) < (w.frame k P).arity) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) (arithmetic k (w.cost k P))) := by
  rw [← itemsAt]
  exact head z k P w G (transfer z k G cap (mounted z k G))

def rowsWidth (k : Nat) := Slot.formulaPeak (BaseProof.items k) + 1

def launchRows (cap : rowsWidth k ≤ (z.seedFrame k P T).arity) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    startRow z k P T (arithmetic k D.fuel) := by
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  exact rowsAt z k R.guarded w ((z.seedFields k P T).launching k) cap

end LaunchBase
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
