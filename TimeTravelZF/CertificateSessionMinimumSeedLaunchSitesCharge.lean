import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesIdentity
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

namespace SeedLaunch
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

open Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Script.Scan
open TreeScan.Travel.Reindex (emptyFrame)
open TreeScan.Travel.Funding (required)
open SeedInput (rootTicket site oldLog startPrice ticketPaid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History
open SourceProgram.Checked
open SourceProgram.Checked.RankRead (grade)
open AnswerCode.Route.Enumeration (permittedAt root)
open Admission.Verify
open ClaimCode.Path (fromEnv)
open TreeScan.Travel.Inputs.Archive.Links (compatible)
open Loaded.ArithmeticSeed.NumericalReply.Checked (choose kind)

def level (z : Fields) (k : Nat) :=
  equals (RankRead.grade (SeedInput.withFormula z k 0 0)) (RankRead.grade (SourceProgram.value (.var 1)))
def signed (z : Fields) (k : Nat) := Pattern.form (SeedInput.withFormula z k) sign
open SeedInput (withFormulaOk withFormula accountProof)
def initialPrice (z : Fields) (k : Nat) (G : Template.Ambient hypotheses width)
    (compat : HistoryRow (language k) hypotheses width (G.tail 0) (level z k)) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (Pattern.form (withFormula z k) startPrice) := by
  let v := (withFormulaOk z k).valid 0
  let u := withFormula z k 0
  let aid := SourceProgram.Checked.AllowanceRead.call (.binary Fuel.allowance (.var 0) (.var 1)) (u 1)
  let value := SourceProgram.value (Term.var (n := 2) 1)
  have ha := Admission.Verify.callOk (Fuel.allowanceOk (Δ := hypotheses) (.var 0) (.var 1)) (v 1)
  let args : Fin 5 → Term 2 := Fin.cases (u 0) (Fin.cases (u 1) (Fin.cases (u 2)
    (Fin.cases aid (Fin.cases value Fin.elim0))))
  have ok : ∀ j, Proof hypotheses (expression width (args j)) :=
    Fin.cases (v 0) (Fin.cases (v 1) (Fin.cases (v 2)
      (Fin.cases ha (Fin.cases (SourceProgram.valueOk _ _) (fun j => Fin.elim0 j)))))
  have admiss : Proof hypotheses (admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  let auth := permittedAt admiss (root _) (Bounds.initial admiss)
  let reserve := RankRead.charge (G.valid 0) (v 1) auth
  let cut := Admission.Verify.Ceiling.extract k (G.valid 0) (v 1) (.var 0) (.var 1)
  let law := Template.Standard.applyFixed (directValid ok) G accountProof
  exact HistoryRow.apply (HistoryRow.apply
    (HistoryRow.apply (law.history (language k)) compat) (cut.history _)) (reserve.history _)


def budgetLaw : Formula 4 :=
  .imp (.eq (sourceF (.var 0)) (.var 1))
    (.imp (.eq (.unary gradeCode (.var 1)) (.unary gradeCode (.var 2)))
      (.imp (Internal.lower (.var 3) (.unary .succ (required (.var 2))))
        (Internal.lower (.var 3) (.unary .succ (required (sourceF (.var 0)))))))

def budgetProof : Proof [] budgetLaw := by
  refine .impIntro (.impIntro (.impIntro ?_))
  exact replaceBound (.refl _) (mapOne .succ (mapOne .succ
    ((mapOne gradeCode (Proof.logical (.premise (.succ (.succ .zero))))).eqTrans
      (.logical (.premise (.succ .zero)))).symmEq)) (.logical (.premise .zero))

def rootOk : Proof hypotheses (expression width (present z k)) :=
  Pattern.exprProof _ ((withFormulaOk z k).valid 0) (rootTicket k)

def ceilingAt (G : Ambient hypotheses width) {x f : Term 2}
    (hx : Proof hypotheses (expression width x))
    (hf : Proof hypotheses (expression width f))
    (src : Row hypotheses width (G.tail 0) (equals (Admission.Verify.sourceAt x) f))
    (compat : HistoryRow (language k) hypotheses width (G.tail 0)
      (equals (RankRead.grade f) (RankRead.grade (SourceProgram.value (.var 1))))) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (NumeralOrder.bound (AllowanceRead.call Admission.limit x)
        (Admission.Verify.read x Admission.amount)) := by
  let aid := AllowanceRead.call Admission.limit x
  let value := SourceProgram.value (Term.var (n := 2) 1)
  have ha := Admission.Verify.callOk (Fuel.allowanceOk (Δ := hypotheses) (.var 0) (.var 1)) hx
  let σ : Fin 4 → Term 2 := Fin.cases x (Fin.cases f (Fin.cases value (Fin.cases aid Fin.elim0)))
  have ok : ∀ j, Proof hypotheses (expression width (σ j)) :=
    Fin.cases hx (Fin.cases hf (Fin.cases (SourceProgram.valueOk _ _)
      (Fin.cases ha (fun j => Fin.elim0 j))))
  have admiss : Proof hypotheses (admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  let auth := permittedAt admiss (root _) (Bounds.initial admiss)
  let reserve := RankRead.charge (G.valid 0) hx auth
  let law := Template.Standard.applyFixed (directValid ok) G budgetProof
  exact HistoryRow.apply (HistoryRow.apply
    (HistoryRow.apply (law.history (language k)) (src.history _)) compat) (reserve.history _)

def ceiling (G : Ambient hypotheses width)
    (compat : HistoryRow (language k) hypotheses width (G.tail 0) (level z k)) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (NumeralOrder.bound (AllowanceRead.call Admission.limit (present z k))
        (Admission.Verify.read (present z k) Admission.amount)) := by
  exact ceilingAt k G (rootOk z k) ((withFormulaOk z k).valid 0 0)
    (Template.Standard.applyFixed (withFormulaOk z k) G (rootSource k)) compat

def marked (w : Fields) (G : Ambient hypotheses width)
    (compat : HistoryRow (language k) hypotheses width (G.tail 0) (level z k))
    (sg : HistoryRow (language k) hypotheses width (G.tail 0) (signed z k)) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (Admission.Verify.yes w.admission (present z k)) := by
  let lateRow := Template.Standard.applyFixed (withFormulaOk z k) G (late k)
  let pay := Template.Standard.applyFixed (withFormulaOk z k) G (accepted k)
  let grant := HistoryRow.apply (HistoryRow.apply (pay.history (language k)) sg)
    (initialPrice z k G compat)
  let rule := Admission.Verify.deduction (G.valid 0) (rootOk z k) (RootCode.gateOk w.test)
    (Fuel.allowanceOk (.var 0) (.var 1))
  exact HistoryRow.apply (HistoryRow.apply
    (HistoryRow.apply (rule.history (language k)) (lateRow.history _)) grant)
      (ceiling z k G compat)

end SeedLaunch

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
