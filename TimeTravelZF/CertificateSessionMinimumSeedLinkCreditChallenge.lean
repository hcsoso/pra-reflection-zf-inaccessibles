import TimeTravelZF.CertificateSessionMinimumSeedLinkCredit
import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditFold
import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditAtoms
import TimeTravelZF.CertificateSessionMinimumSeedPrior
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

open ClaimCode.Path.ArithmeticRead.Logic
open ClaimCode.Path.ArithmeticRead.Logic.Machine (truth readTruth)
open Bounds (inForm)
open Walk (Action)

namespace Root
variable {n : Nat} {Δ : List (Formula n)} {m x g : Term n}

def transferDenial (ctx : Proof Δ (envOk (baseWidth m) g))
    (ok : Proof Δ (inForm m x))
    (no : Row Δ (baseWidth m) g (Assembly.neg (raisedGoal (Translation.translated x .zero)))) :
    Row Δ (baseWidth m) g (Assembly.neg (truth x (tuple m))) := by
  let h := negCtx g (raisedGoal (Translation.translated x .zero)) (truth x (tuple m))
  have input := SeedDescent.Tests.Laws.widen (addZero m).symmEq ok
  have p := Scope.prove Scope.Rules.atoms false m h .zero input
  have r := widthCast (addZero (baseWidth m)).symmEq p
  have y := invCast (readTruth (tuple m) ok) (Proof.refl (raisedGoal (Translation.translated x .zero))) r
  have z := applyInvariant ctx (negative y)
  exact ⟨_,applyRow ctx z.conjRight.conjLeft z.conjRight.conjRight no.check⟩

def challenge (ctx : Proof Δ (envOk (baseWidth m) g))
    (ok : Proof Δ (inForm m x))
    (no : Row Δ (baseWidth m) g (raisedGoal (Assembly.neg (Translation.translated x .zero)))) :
    Challenge Δ (baseWidth m) g (frame m) (tuple m) m x := by
  have le := withinOf (Δ := Δ) (addZero (baseWidth m))
  have v := vectors ctx le
  let r := no.cast (negateAction .shift (d := .zero) (.refl _))
  exact ⟨ctx,v.conjLeft,v.conjRight.conjLeft,ok,matched ctx le,transferDenial ctx ok r⟩

end Root

def seedChallenge :
    let G := z.answerScope k P rest fallback T a (z.physicalSlots k) (z.physicalValid k)
    Challenge hypotheses (.unary .succ width) (G.tail 0) (Root.frame (.var 0)) (Root.tuple (.var 0))
      (.var 0) (.var 1) := by
  let G := z.answerScope k P rest fallback T a (z.physicalSlots k) (z.physicalValid k)
  let U := z.seedFields k P T
  let H := (Template.Ambient.empty hypotheses width).push (sourceOk k)
  let L := raisedGoal (Assembly.neg (U.initial k (U.predecessor k)))
  let B := z.responseAt k P rest fallback T a (z.physicalSlots k)
  have no := underPrefix (g := H.tail 1) [B,L] (G.valid 0) (Lifting.weaken (negOk checkedConclusion))
  exact Root.challenge (G.valid 0) (Bounds.initial (.logical (.premise .zero))) ⟨_,no⟩

def deliverFromRoot
    (link :
      let D := z.seedRun k P rest fallback T.scan (.zero 2)
      let G := z.answerScope k P rest fallback T (SeedInput.args D) (z.physicalSlots k) (z.physicalValid k)
      Row hypotheses (.unary .succ width) (G.tail 0)
        (agreesAt (SeedInput.newTicket z k) (Root.frame (.var 0)) (SourceProgram.value (.var 1)))) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.seedAnswer k P rest fallback T (SeedInput.args D) (z.physicalSlots k) := by
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  exact z.deliverFromLink k P rest fallback T
    (z.priorRecognized k P rest fallback T (SeedInput.args D))
    (z.seedChallenge k P rest fallback T (SeedInput.args D)) link

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
