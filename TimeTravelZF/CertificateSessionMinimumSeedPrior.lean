import TimeTravelZF.CertificateSessionMinimumSeedPriorPayment
import TimeTravelZF.CertificateSessionMinimumSeedPriorZero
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

def conversion {S : Slot 2} (gt : 3 < S.arity) (q : Program 1) :
    Procedure S [] (.imp (Stored.valid (InitialProof.test k) (.var (n := 1) 0))
      (Stored.valid (test (Mode.Screen.ordinary k q)) (.var 0))) := by
  let l := Term.var (n := 1) 0
  let D := Stored.valid (InitialProof.test k) l
  unfold Stored.valid
  rw [freshCheck]
  refine .impIntro (.allIntro (.impIntro ?_))
  let Γ := mem (rise l) (.var 0) :: [D.weaken]
  have first : Procedure S Γ D.weaken := .logical (.premise (.succ .zero))
  unfold D at first
  rw [Stored.wkValid] at first
  have h := first.allElim (.var 0)
  have eq : (Formula.imp (mem (rise (rise l)) (.var 0))
      (Stored.check (InitialProof.test k) (.var 0))).instantiate (.var 0) =
      .imp (mem (rise l) (.var 0)) (InitialProof.claim k (.var 0)) := by
    rw [InitialProof.readTest]
    simp only [InitialProof.claim,Mode.Screen.catalog,Mode.tag,frameOf,fst,snd,sourceF,Script.Scan.hd,
      Provenance.prior,Formula.neg,Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,
      Term.subst_zero,Term.subst_one,numberSubst,Term.subst,mem,dropRise,Fin.cases_zero]
  unfold Stored.valid at h
  rw [eq] at h
  have data := h.impElim (.logical (.premise .zero))
  have e := Mode.Screen.off gt (Mode.Screen.catalogRead gt _) q (legacyGate Mode.baseline k)
    data.conjLeft
  exact .chainEq gt (Mode.Screen.sameTest gt e) data.conjRight

end SeedPrior

def priorRecognized :
    z.answerRow k P rest fallback T a (z.physicalSlots k) (SeedPrior.recognized z k P T) := by
  cases k with
  | zero => exact z.priorZero P rest fallback T a
  | succ j =>
    let k := j+1
    let Q := firstPorts k P T
    let w := z.catalogFields k Q
    let R := fullPorts k Q
    let S := z.seedFrame k P T
    let G := z.answerScope k P rest fallback T a (z.physicalSlots k) (z.physicalValid k)
    let room := w.screenRoom k (receiverPorts k Q)
    let rule := SeedPrior.conversion k room.wide (w.rawAt k R.guarded)
    let v := SeedPrior.logOk z k
    let r := rule.run (w.guardedFrame k R) v G
    have step : HistoryRow (language k) hypotheses (.unary .succ width) (G.tail 0)
        (S.form (SeedPrior.logSlots z k) (Stored.valid
          (SeedPrior.test (Mode.Screen.ordinary k (w.rawAt k R.guarded))) (.var 0))) :=
      HistoryRow.apply (r.history _) (SeedPrior.charged z P T j G)
    unfold SeedPrior.recognized Stored.valid
    unfold Stored.valid at step
    rw [SeedPrior.freshCheck] at step ⊢
    have e := z.catalogInspection k Q (.var 0) (extend (SeedPrior.logSlots z k))
    exact step.cast (mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _) e.symmEq))

def priorBook :
    z.answerRow k P rest fallback T a (z.physicalSlots k)
      (book (SeedInput.oldBook z k) (z.seedGuard k P T (z.physicalSlots k)) answerBody) := by
  let G := z.answerScope k P rest fallback T a (z.physicalSlots k) (z.physicalValid k)
  exact SeedPrior.close z k P T (G.valid 0) (z.priorRecognized k P rest fallback T a)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
