import TimeTravelZF.CertificateSessionMinimumSeedLinkCredit
import TimeTravelZF.CertificateSessionMinimumSeedLaunchSites
import TimeTravelZF.CertificateSignVerified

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
open AnswerCode.Route
open Service (keyLine readKey numeralStep)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Path (fromEnv)
open Inaccessible.Induction
open Coding Stopping
open Admission.Verify.Issue (offsetEq)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied (Challenge)
open ClaimCode.Operand.Closure.Archive.Descent (agreesAt)
open TreeScan.Travel.Inputs.Archive.Links (sourceF compatible)
open ClaimCode.Path.ArithmeticRead (direct)

namespace SeedInput


open Template (Ambient)
open SourceProgram.Checked (valueGround)
open SeedLaunch (level signed)
def shapes : Formula 2 := compatible (.var 0) (.var 1)
def shapeArgs (z : Fields) (k : Nat) (d : Nat) :=
  (fun i : Fin 2 => Fin.cases (motive := fun _ => Term 2) (withFormula z k d 0) (Fin.cases (SourceProgram.value (.var 1)) Fin.elim0) i)
def shapesAt (z : Fields) (k : Nat) (d : Nat) :=
  Pattern.form (direct (shapeArgs z k d)) shapes

def baseOk (d : Nat) : ∀ i, Proof hypotheses (expression (Pattern.width width d) (shapeArgs z k d i)) :=
  Fin.cases ((withFormulaOk z k).valid d 0)
    (Fin.cases (SourceProgram.valueOk _ _) (fun j => Fin.elim0 j))

def compatibleLaw : Proof (n := 3) []
    (.imp (.eq (sourceF (.var 0)) (.var 1))
      (.imp (comparison (.var 0) (.var 2)) (compatible (.var 1) (.var 2)))) := by
  refine .impIntro (.impIntro ?_)
  have src : Proof [comparison (.var 0) (.var 2),.eq (sourceF (.var 0)) (.var 1)]
      (.eq (sourceF (.var 0)) (.var 1)) := .logical (.premise (.succ .zero))
  have agree : Proof [comparison (.var 0) (.var 2),.eq (sourceF (.var 0)) (.var 1)]
      (comparison (.var 0) (.var 2)) := .logical (.premise .zero)
  exact .conjIntro ((mapOne _ src.symmEq).eqTrans agree.conjLeft)
    ((mapOne _ src.symmEq).eqTrans agree.conjRight)

def shiftedShapes {g f : Term 2} (ctx : Proof hypotheses (envOk (.unary .succ width) g))
    (link : Row hypotheses (.unary .succ width) g (agreesAt (newTicket z k) f (SourceProgram.value (.var 1)))) :
    Row hypotheses (.unary .succ width) g (shapesAt z k 1) := by
  let t := SourceProgram.value (Term.var (n := 2) 1)
  let x := withFormula z k 1 0
  let args : Fin 3 → Term 2 := Fin.cases (newTicket z k) (Fin.cases x (Fin.cases t Fin.elim0))
  have ok : ∀ j, Proof hypotheses (expression (.unary .succ width) (args j)) :=
    Fin.cases (newTicketOk z k) (Fin.cases ((withFormulaOk z k).valid 1 0)
      (Fin.cases (SourceProgram.valueOk _ _) (fun j => Fin.elim0 j)))
  let v := directValid ok
  let src := Template.Standard.applyFixed (directValid ((withFormulaOk z k).valid 1))
    (fromEnv ctx) (rootSource k)
  let law := Template.Standard.applyFixed v (fromEnv ctx) compatibleLaw
  have hc := Pattern.formProof v.valid (comparison (.var 0) (.var 2))
  have ho := Pattern.formProof (directValid (baseOk z k 1)).valid shapes
  let eq := Row.left ctx hc link
  exact ⟨_,applyRow ctx ho (applyRow ctx (arrowOk hc ho) law.check src.check) eq.check⟩

def lowerShapes (t : Term 2) : Proof hypotheses (.eq (instanceOf (shapesAt z k 1) t) (shapesAt z k 0)) := by
  have h : Template.Standard.Fits hypotheses (.inst t) 0 (fun d => shapeArgs z k (d+1)) (fun d => shapeArgs z k d) Term.var := by
    intro d i
    rw [Nat.zero_add]
    exact Fin.cases ((withFormulaOk z k).stable.subst d d (by omega) 0 t)
      (Fin.cases ((valueGround _).fixed _ _) (fun l => Fin.elim0 l)) i
  exact (Walk.Action.instanceEq _ _).eqTrans (h.formula shapes)


def shapesFromLink (G : Ambient hypotheses width) {f : Term 2}
    (link : Row hypotheses (.unary .succ width) (outerCtx (G.tail 0))
      (agreesAt (newTicket z k) f (SourceProgram.value (.var 1)))) :
    Row hypotheses width (G.tail 0) (shapesAt z k 0) := by
  let h := shiftedShapes z k (G.outer.valid 0) link
  let child := Pattern.formProof (directValid (baseOk z k 1)).valid shapes
  let all := everyRow (G.valid 0) child h.check
  let t := Assembly.literalOk (Δ := hypotheses) width
  exact Row.cast ⟨_,specializeRow (G.valid 0) (Instancing.preserves child t) t all⟩
    (lowerShapes z k _)

def shapeSignLaw : Proof (n := 2) [] (.imp shapes (.imp (Frozen.signs (.var 1)) (Frozen.signs (.var 0)))) :=
  .impIntro (.impIntro (Frozen.passShape (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def signsFromShapes (G : Ambient hypotheses width)
    (h : Row hypotheses width (G.tail 0) (shapesAt z k 0)) :
    HistoryRow (language k) hypotheses width (G.tail 0) (signed z k) := by
  let v := directValid (baseOk z k 0)
  let law := Template.Standard.applyFixed v G shapeSignLaw
  have admiss : Proof hypotheses (admissible (.var 0) (.var 1)) := .logical (.premise .zero)
  let cert := SourceProgram.Checked.SignRead.Build.certificate (G.valid 0) (Bounds.initial admiss)
  exact HistoryRow.apply (HistoryRow.apply (law.history _) (h.history _)) (cert.history _)

def levelFromShapes (G : Ambient hypotheses width)
    (h : Row hypotheses width (G.tail 0) (shapesAt z k 0)) :
    HistoryRow (language k) hypotheses width (G.tail 0) (level z k) := by
  have e := Pattern.formProof (directValid (baseOk z k 0)).valid
    (.eq (.unary gradeCode (.var 0)) (.unary gradeCode (.var 1)))
  exact (Row.right (G.valid 0) e h).history _

end SeedInput

open SeedInput (shapesFromLink levelFromShapes signsFromShapes)
def launchSitesFromLink {f : Term 2}
    (link : Row hypotheses (.unary .succ width) (outerCtx (((z.seedFields k P T).launching k).tail 0))
      (agreesAt (SeedInput.newTicket z k) f (SourceProgram.value (.var 1)))) :=
  let G := (z.seedFields k P T).launching k
  let h := shapesFromLink z k G link
  z.launchSites k P rest fallback T (levelFromShapes z k G h) (signsFromShapes z k G h)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
