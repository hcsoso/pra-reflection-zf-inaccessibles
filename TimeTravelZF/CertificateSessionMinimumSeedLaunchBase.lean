import TimeTravelZF.CertificateSessionMinimumSeedCargo
import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseWidth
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

def arithmetic (fuel : Program 1) :=
  Loaded.ArithmeticSeed.rows k (headerOf k fuel).budget (.var 27) (.var 0) (.var 1)
    (.var 10) (.var 17) (.var 18) (.var 13) (.var 14) (.var 15) (.var 16)

def startRow (A : Formula 29) :=
  HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
    ((z.seedFrame k P T).form (z.physicalSlots k) A)

def combine (A B C D E : Formula 29)
    (a : startRow z k P T A) (b : startRow z k P T B) (c : startRow z k P T C)
    (d : startRow z k P T D) (e : startRow z k P T E) :
    startRow z k P T (.conj A (.conj B (.conj C (.conj D E)))) := by
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  let G := (z.seedFields k P T).launching k
  have gt : 3 < (z.seedFrame k P T).arity := ((w.bind k R.guarded).room k (frameWidth k)).wide
  let u := (assemble gt A B C D E).run (w.guardedFrame k R) (z.physicalValid k) G
  exact ((((HistoryRow.apply (u.history (language k)) a).apply b).apply c).apply d).apply e

end LaunchBase
open LaunchBase (startRow)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites

def launchBase
    (cap : LaunchBase.Room k (z.seedFrame k P T))
    (hc : LaunchBase.cargoWidth k ≤ (z.seedFrame k P T).arity)
    (rows : let D := z.seedRun k P rest fallback T.scan (.zero 2)
            startRow z k P T (LaunchBase.arithmetic k D.fuel))
    (scan : let D := z.seedRun k P rest fallback T.scan (.zero 2)
            startRow z k P T (Inaccessible.Induction.Transfer.checked D.scanner .zero (.var 12) (.var 14))) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    startRow z k P T (SeedInput.requirement D) := by
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let G := (z.seedFields k P T).launching k
  let ok := w.guardedFrame k R
  have gt := ((w.bind k R.guarded).room k (frameWidth k)).wide
  let first := LaunchBase.available z k R.guarded w G
  let next := LaunchBase.cargo z k R.guarded w G ok hc
  let last := LaunchBase.checked z k R.guarded w D.scanner G ok gt cap scan
  exact LaunchBase.combine z k P T (Fields.prepared k D.fuel) (sourceCargo k D.fuel D.scanner)
    (oldSites D.site (.var 10)) (LaunchBase.arithmetic k D.fuel) (LaunchBase.result k D.fuel D.scanner)
    first next (z.physicalSites k P rest fallback T) rows last

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
