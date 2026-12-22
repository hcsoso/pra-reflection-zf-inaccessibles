import TimeTravelZF.CertificateSessionMinimumSeedLaunchBasePhysical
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

def args : Fin 2 → Term 10 := Fin.cases (.var 1) (Fin.cases (.var 2) Fin.elim0)

theorem matchHead (i : Fin 29) (h : 21 ≤ i.val ∧ i.val < 27) :
    SeedInput.layout k i = (headPattern k i).subst args := by
  rw [headSub]
  have cases₀ : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases cases₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def agreement (w : Fields) (d : Nat) (i : Fin 29) :
    let σ := z.physicalSlots k
    let S := w.frame k P
    let f := (w.bind k P).priceChannel k (frameWidth k)
    Proof hypotheses (.eq (σ d i) (S.expr (σ d) (rehead k f i))) := by
  dsimp only
  let σ := fun _ : Nat => z.physicalSlots k d
  let S := w.frame k P
  let f := (w.bind k P).priceChannel k (frameWidth k)
  let τ := SeedInput.join (z.startSlots k) (z.rootSlots k)
  let u := fun j => Pattern.expr (τ d) (args j)
  let v := S.plug σ (headerSlots f) 0
  by_cases h : 21 ≤ i.val ∧ i.val < 27
  · change Proof hypotheses (.eq (Pattern.expr (τ d) (SeedInput.layout k i))
      (S.expr (σ 0) (rehead k f i)))
    rw [rehead,ite_eq_left h,matchHead k i h,exprSub,← S.plugTerm σ (headerSlots f) (headPattern k i)]
    have agree (j : Fin 2) : Proof hypotheses (.eq (u j) (v j)) := by
      refine Fin.cases ?_ (Fin.cases ?_ (fun l => Fin.elim0 l)) j
      · exact .refl _
      · exact w.priceAgreement k (frameWidth k) P (σ 0) (.var 20)
    have bound : Slot.termPeak (headPattern k i) < S.arity :=
      Nat.le_trans (Nat.succ_le_succ (Slot.below (fun j => Slot.termPeak (headPattern k j)) i))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (frameHeader k) (w.frameSize k P)))
    exact (exprAgreement u v agree _).eqTrans (S.staticTerm v _ bound)
  · rw [rehead,ite_eq_right h]
    exact .refl _

end LaunchBase

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
