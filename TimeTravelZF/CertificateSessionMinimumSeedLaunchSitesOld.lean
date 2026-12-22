import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesTransport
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

def atTerm (S : Slot 2) (q : Program 1) (u : Slots 2 4) (log : Term 4) :=
  listed S q (Pattern.expr (u 0) log)

def nil {S : Slot 2} (gt : 3 < S.arity) (ok : S.Good hypotheses)
    (G : Ambient hypotheses width) (q : Program 1) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (atTerm S q (SeedInput.withFormula z k) .zero) := by
  let v := (SeedInput.withFormulaOk z k).plug (fun _ : Fin 2 => Term.zero)
  let r := (blank gt q).run ok v G
  exact (r.history (language k)).cast (align S gt q _ .zero (by decide) (by decide))

def paid (G : Ambient hypotheses width) :
    Row hypotheses width (G.tail 0)
      (Pattern.form (SeedInput.withFormula z k) (Internal.lower (.var 2) (.numeral 35))) :=
  priceRow k (G.valid 0) ((SeedInput.withFormulaOk z k).valid 0 1) (.var 0) (.var 1)

def put (j i : Nat) (q : Loaded.Request) (lt : i < j+1)
    {S : Slot 2} (room : SeedRoom (j+1) S) (caps : ScreenRoom (j+1) S)
    (ok : S.Good hypotheses) (G : Ambient hypotheses width) (raw adm : Program 1)
    (log : Term 4)
    (old : HistoryRow (language (j+1)) hypotheses width (G.tail 0)
      (atTerm S (Mode.Screen.site (j+1) raw adm) (SeedInput.withFormula z (j+1)) log)) :
    HistoryRow (language (j+1)) hypotheses width (G.tail 0)
      (atTerm S (Mode.Screen.site (j+1) raw adm) (SeedInput.withFormula z (j+1))
        (Loaded.Journal.put j i q (SeedInput.site (j+1)) log)) := by
  let k := j+1
  let t := LaunchProof.ticket j i q (SeedInput.site k) log
  let σ := SeedInput.withFormula z k
  let v := SeedInput.withFormulaOk z k
  let hx := Pattern.exprProof _ (v.valid 0) log
  let hy := Pattern.exprProof _ (v.valid 0) t
  let A := LaunchProof.facts k (.var (n := 2) 1)
  let τ := direct (args (Pattern.expr (σ 0) log) (Pattern.expr (σ 0) t))
  let r := Template.Standard.applyFixed v G (LaunchProof.rule j i q lt log)
  have h : HistoryRow (language k) hypotheses width (G.tail 0) (Pattern.form τ A) :=
    HistoryRow.apply (r.history _) ((paid z k G).history _)
  have p := h.cast (S.staticForm τ A (fits k caps))
  let rule := (priorRule k room.wide raw adm).run ok (validArgs hx hy) G
  exact add k room ok G _ hx hy old (HistoryRow.apply (rule.history _) p)

def previous {S : Slot 2} (room : SeedRoom k S) (caps : ScreenRoom k S)
    (ok : S.Good hypotheses) (G : Ambient hypotheses width) (raw adm : Program 1) :
    HistoryRow (language k) hypotheses width (G.tail 0)
      (atTerm S (Mode.Screen.site k raw adm) (SeedInput.withFormula z k) (SeedInput.oldLog k)) := by
  cases k with
  | zero => exact nil z 0 room.wide ok G _
  | succ j =>
    let g := SeedInput.site (j+1)
    suffices all : ∀ i, i ≤ j+1 → HistoryRow (language (j+1)) hypotheses width (G.tail 0)
        (atTerm S (Mode.Screen.site (j+1) raw adm) (SeedInput.withFormula z (j+1))
          (Loaded.Journal.book j g i)) by
      change HistoryRow _ _ _ _ (atTerm _ _ _ (Loaded.read g (Loaded.Journal.plan j).log))
      rw [Loaded.Journal.logEq]
      exact all _ (Nat.le_refl _)
    intro i hi
    induction i with
    | zero => exact nil z (j+1) room.wide ok G _
    | succ i ih =>
      rw [Loaded.Journal.book]
      exact put z j i .collection hi room caps ok G raw adm _
        (put z j i .roofs hi room caps ok G raw adm _ (ih (by omega)))

end SeedLaunch

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
