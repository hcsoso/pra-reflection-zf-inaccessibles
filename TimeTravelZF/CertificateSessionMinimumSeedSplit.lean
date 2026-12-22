import TimeTravelZF.CertificateSessionMinimumSeedBookBridge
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
namespace SeedInput

def site (k : Nat) : Term 4 := Launch.root k (.var 2) (.var 1)
def oldLog (k : Nat) := (prior k (site k)).log

def rootTicket (k : Nat) :=
  let g := site k
  let t := Service.Least.Initial.memo k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (Loaded.field 11 emptyFrame) .zero
  Links.target t (OrdinaryCall.reference (oldLog k) (.var 0) .zero .zero .zero)

def oldBook (z : Fields) (k : Nat) := Pattern.expr (withFormula z k 1) (oldLog k)
def newTicket (z : Fields) (k : Nat) := Pattern.expr (withFormula z k 1) (rootTicket k)

theorem logParts (z : Fields) (k : Nat) :
    z.physicalSlots k 1 10 = JournalExtension.appended (oldBook z k) (newTicket z k) := rfl

def oldBookOk (z : Fields) (k : Nat) :
    Proof hypotheses (expression (.unary .succ width) (oldBook z k)) :=
  Pattern.exprProof _ ((withFormulaOk z k).valid 1) (oldLog k)

def newTicketOk (z : Fields) (k : Nat) :
    Proof hypotheses (expression (.unary .succ width) (newTicket z k)) :=
  Pattern.exprProof _ ((withFormulaOk z k).valid 1) (rootTicket k)

end SeedInput
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
