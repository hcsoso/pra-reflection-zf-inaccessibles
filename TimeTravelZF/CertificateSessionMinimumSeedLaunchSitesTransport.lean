import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesRule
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

def args (x y : Term 2) : Fin 2 → Term 2 := Fin.cases x (Fin.cases y Fin.elim0)
def listed (S : Slot 2) (q : Program 1) (x : Term 2) :=
  S.form (direct (args x x)) (oldSites q (.var 0))

def align (S : Slot 2) (gt : 3 < S.arity) (q : Program 1) (σ : Slots 2 2) (l : Term 2)
    (a : Slot.termPeak (size l) < 4) (b : Slot.termPeak (Travel.pair l .zero) < 4) :
    Proof hypotheses (.eq (S.form σ (oldSites q l)) (listed S q (Pattern.expr (σ 0) l))) := by
  let τ := direct (args (Pattern.expr (σ 0) l) (Pattern.expr (σ 0) l))
  have first := (S.staticTerm (Δ := hypotheses) (σ 0) (size l)
    (Nat.lt_of_lt_of_le a gt)).symmEq.eqTrans (S.staticTerm (τ 0) (size (.var 0))
      (Nat.lt_of_lt_of_le (by decide) gt))
  have second := (S.staticTerm (Δ := hypotheses) (σ 0) (Travel.pair l .zero)
    (Nat.lt_of_lt_of_le b gt)).symmEq.eqTrans (S.staticTerm (τ 0) (Travel.pair (.var 0) .zero)
      (Nat.lt_of_lt_of_le (by decide) gt))
  exact pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode first (mapTwo .nodeCode second (.refl _)))))) (.refl _)

def validArgs {x y : Term 2} (hx : Proof hypotheses (expression width x))
    (hy : Proof hypotheses (expression width y)) : Admissible hypotheses (direct (args x y)) width :=
  directValid (Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)))

def add {S : Slot 2} (room : SeedRoom k S) (ok : S.Good hypotheses)
    (G : Ambient hypotheses width) (q : Program 1) {x y : Term 2}
    (hx : Proof hypotheses (expression width x)) (hy : Proof hypotheses (expression width y))
    (old : HistoryRow (language k) hypotheses width (G.tail 0) (listed S q x))
    (next : HistoryRow (language k) hypotheses width (G.tail 0)
      (S.form (direct (args x y)) (Provenance.prior q (.var 1)))) :
    HistoryRow (language k) hypotheses width (G.tail 0) (listed S q (appended x y)) := by
  let σ := direct (args x y)
  let l := snoc (.var (n := 2) 0) (.var 1)
  let r := (extendRule k room q).run ok (validArgs hx hy) G
  have h := HistoryRow.apply (HistoryRow.apply (r.history (language k)) old) next
  exact h.cast (align S room.wide q σ l (by decide) (by decide))

end SeedLaunch

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
