import TimeTravelZF.CertificateSessionMinimumSeedLaunchBaseVector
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
set_option maxHeartbeats 450000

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

def transfer {S : Slot 2} (G : Ambient hypotheses width)
    {A : Formula 29} (cap : Slot.formulaPeak A < S.arity)
    (h : HistoryRow (language k) hypotheses width (G.tail 0)
      (Pattern.form (withFormula z k) (A.subst (baseVector k)))) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (S.form (z.physicalSlots k) A) := by
  rw [← Template.Alignment.plugForm,← LaunchBase.physical] at h
  exact h.cast (S.staticForm _ _ cap)

def head (w : Fields) (G : Ambient hypotheses width)
    {A : Formula 29} (h : HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) A)) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) (A.subst (w.inputHeader k P))) := by
  let σ := z.physicalSlots k
  let S := w.frame k P
  have e := sameForm S σ (S.plug σ (w.inputHeader k P)) (agreement z k P w) A
  rw [S.plugForm] at e
  exact h.cast e

def safe (k : Nat) := Formula.conj (FamilyCode.ready k) (FamilyCode.physical k)

theorem safeAt :
    (safe k).subst (baseVector k) =
      Restart.available k (History.header (SeedInput.site k))
        (Mixed.now k (.zero 3) (SeedInput.site k) .zero)
        (Labels.initial k (.zero 3) (SeedInput.site k)) := by
  unfold safe FamilyCode.ready FamilyCode.physical FamilyCode.fixed Layout.scheme
  rw [Formula.subst,Dynamic.subL,Dynamic.subL,Dynamic.subL,Dynamic.subL,Dynamic.subR,Full.subScheme]
  rfl

def valid : Proof [] ((safe k).subst (baseVector k)) := by
  rw [safeAt]
  exact .conjIntro (Mixed.beginSafe k (.zero 3) (.var 2) (.var 1)).conjLeft
    (BaseProof.physical (.zero 3) k (.var 2) (.var 1))

def available (w : Fields) (G : Ambient hypotheses width) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      ((w.frame k P).form (z.physicalSlots k) (Fields.prepared k (w.cost k P))) := by
  have l : formulaPeak (FamilyCode.ready k) + 1 ≤ frameWidth k :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have r : formulaPeak (FamilyCode.physical k) + 1 ≤ frameWidth k :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have cap : formulaPeak (safe k) < (w.frame k P).arity := by
    rw [safe,formulaPeak]
    exact Nat.max_lt.mpr ⟨Nat.le_trans l (w.frameSize k P), Nat.le_trans r (w.frameSize k P)⟩
  rw [← subPrepared]
  let h := Template.Standard.applyFixed (withFormulaOk z k) G (valid k)
  exact head z k P w G (transfer z k G cap (h.history _))

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
