import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseStatic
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

def result (fuel : Program 1) (scanner : Program 3) :=
  variableSite fuel scanner k (.var 20) (.var 27) (.var 11) (.var 12) (.var 13) (.var 14) baseState.current

def siteRule (fuel : Program 1) (scanner : Program 3) {S : Slot 2} (gt : 3 < S.arity) :
    Procedure S [] (.imp placement (.imp (pack k) (.imp (demanded fuel)
      (.imp (Transfer.checked scanner .zero (.var 12) (.var 14)) (result k fuel scanner))))) := by
  let Δ := [Transfer.checked scanner .zero (.var (n := 29) 12) (.var 14), demanded fuel, pack k, placement]
  have checks : Procedure S Δ (Transfer.checked scanner .zero (.var 12) (.var 14)) := .logical (.premise .zero)
  have p : Procedure S Δ (pack k) := .logical (.premise (.succ (.succ .zero)))
  have wd := p.conjRight.conjRight.conjLeft.impElim checks.conjRight
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  exact join gt (.logical (.premise (.succ (.succ (.succ .zero))))) (join gt p.conjLeft
    (join gt (.logical (.premise (.succ .zero))) (join gt p.conjRight.conjLeft (join gt wd
      (join gt p.conjRight.conjRight.conjRight checks.conjLeft)))))

def assemble {n} {S : Slot 2} (gt : 3 < S.arity) (A B C D E : Formula n) :
    Procedure S [] (.imp A (.imp B (.imp C (.imp D (.imp E
      (.conj A (.conj B (.conj C (.conj D E))))))))) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (join gt (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (join gt (.logical (.premise (.succ (.succ (.succ .zero)))))
        (join gt (.logical (.premise (.succ (.succ .zero))))
          (join gt (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))))))

def checked (w : Fields) (scanner : Program 3) (G : Ambient hypotheses width)
    (ok : (w.frame k P).Good hypotheses) (gt : 3 < (w.frame k P).arity)
    (cap : Room k (w.frame k P))
    (h : HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) (Transfer.checked scanner .zero (.var 12) (.var 14)))) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) (result k (w.cost k P) scanner)) := by
  let u := (siteRule k (w.cost k P) scanner gt).run ok (z.physicalValid k) G
  let a := HistoryRow.apply (u.history (language k)) (placed z k G cap)
  let b := HistoryRow.apply a (staticRows z k G cap)
  let c := HistoryRow.apply b (funded z k P w G cap)
  exact HistoryRow.apply c h

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
