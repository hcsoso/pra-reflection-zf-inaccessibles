import TimeTravelZF.CertificateSessionMinimumSeedSplit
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
open TreeScan.Travel (mem)
open Template (Row pairMove)
open History.Generate.Command
open Launch.BankSeed.Numerals.Batch
open Supply.Physical.Opening.Birth
open OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Cross.Vault.Outer.SetBirth
open TreeScan.Travel.Reindex (emptyFrame)
open TreeScan.Travel.Inputs.Archive
open TreeScan.Travel.Funding (required)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open Template.Bundle (Family)
open JournalExtension
open FamilyCode (presence)
open Inaccessible.Deduction.Permanent.Merge
open Inaccessible.Deduction.Permanent (controls)
open History
open TreeScan (replaceBound)
open TreeScan.Travel (pair)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

namespace SeedInput

def charge {m : Nat} (x : Term m) :=
  Internal.lower (pageBalance x) (required (sourceF x))

def startPrice : Formula 4 := Internal.lower (.var 2) (required (.var 0))

def boardFuel {Γ : List (Formula 4)} :
    Proof Γ (.eq (Frame.fuel (Loaded.priorBoard k (site k))) (.unary .succ (.var 2))) := by
  let g := site k
  let h := header g
  have saved := batchControl (Δ := Γ) k h.budget h.archive h.base h.height 3
  have base : Proof Γ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  exact ((mapOne .leftCode (saved.eqTrans base)).eqTrans (pairFields.left _ _)).eqTrans
    (mapOne .succ (Launch.readRoot k (.var 2) (.var 1)).fuel)

def ticketPaid :
    Proof [] (.imp startPrice (charge (rootTicket k))) := by
  let g := site k
  let h := header g
  have eq := atStamp (Δ := [startPrice]) 11 k h.budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)
  have src := sourceAt (Δ := [startPrice]) 11 k h.budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)
  exact .impIntro (replaceBound (eq.eqTrans (boardFuel k)).symmEq
    (mapOne .succ (mapOne gradeCode src)).symmEq
    (withinNext (show Proof [startPrice] startPrice from .logical (.premise .zero))))

end SeedInput

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
