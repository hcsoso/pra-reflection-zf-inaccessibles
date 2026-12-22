import TimeTravelZF.CertificateSessionMinimumSeedLegalDebit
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
open TreeScan (replaceBound)
open TreeScan.Travel (pair)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

open SourceProgram.Checked
open SourceProgram.Checked.RankRead (grade)
open AnswerCode.Route.Enumeration (permittedAt root)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked.NumeralOrder (bound)
open TreeScan (extendBound)
variable {g : Term 2}
namespace SeedInput

def accounting : Formula 5 :=
  Formula.imp (.eq (.unary gradeCode (.var 0)) (.unary gradeCode (.var 4)))
    (.imp (Internal.lower (.var 2) (.var 3))
      (.imp (Internal.lower (.var 3) (.unary .succ (required (.var 4))))
        (Internal.lower (.var 2) (required (.var 0)))))

def accountProof : Proof [] accounting := by
  refine .impIntro (.impIntro (.impIntro ?_))
  exact replaceBound (.refl _) (mapOne .succ
    (Proof.symmEq (.logical (.premise (.succ (.succ .zero))))))
    (extendBound (.logical (.premise (.succ .zero))) (withinPrev (.logical (.premise .zero))))

def afterBind (z : Fields) (k : Nat) : Slots 2 4 := fun d => withFormula z k (d+1)
def afterValid (z : Fields) (k : Nat) :
    Admissible hypotheses (afterBind z k) (.unary .succ width) where
  valid d i := by
    change Proof hypotheses (expression (Pattern.width (Pattern.width width 1) d) _)
    rw [Template.Root.widthAdd,Nat.add_comm 1 d]
    exact (withFormulaOk z k).valid (d+1) i
  stable := {
    shift := fun d j le => (withFormulaOk z k).stable.shift (d+1) j (by omega)
    subst := fun d j le => (withFormulaOk z k).stable.subst (d+1) j (by omega) }

def gradeEq (z : Fields) (k : Nat) :=
  equals (grade (withFormula z k 1 0)) (grade (SourceProgram.value (.var 1)))

def initialPrice (z : Fields) (k : Nat) (G : Template.Ambient hypotheses (.unary .succ width))
    (compat : HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0) (gradeEq z k)) :
    HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0)
      (Pattern.form (afterBind z k) startPrice) := by
  let v := (withFormulaOk z k).valid 1
  let u := withFormula z k 1
  let aid := SourceProgram.Checked.AllowanceRead.call (.binary Fuel.allowance (.var 0) (.var 1)) (u 1)
  let value := SourceProgram.value (Term.var (n := 2) 1)
  have ha := Admission.Verify.callOk (Fuel.allowanceOk (Δ := hypotheses) (.var 0) (.var 1)) (v 1)
  let args : Fin 5 → Term 2 := Fin.cases (u 0) (Fin.cases (u 1) (Fin.cases (u 2)
    (Fin.cases aid (Fin.cases value Fin.elim0))))
  have ok : ∀ j, Proof hypotheses (expression (.unary .succ width) (args j)) :=
    Fin.cases (v 0) (Fin.cases (v 1) (Fin.cases (v 2)
      (Fin.cases ha (Fin.cases (SourceProgram.valueOk _ _) (fun j => Fin.elim0 j)))))
  have admiss : Proof hypotheses (admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  let auth := permittedAt admiss (root _) (Bounds.initial admiss)
  let reserve := RankRead.charge (G.valid 0) (v 1) auth
  let cut := Admission.Verify.Ceiling.extract k (G.valid 0) (v 1) (.var 0) (.var 1)
  let law := Template.Standard.applyFixed (directValid ok) G accountProof
  exact HistoryRow.apply (HistoryRow.apply
    (HistoryRow.apply (law.history (language k)) compat) (cut.history _)) (reserve.history _)

end SeedInput

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
