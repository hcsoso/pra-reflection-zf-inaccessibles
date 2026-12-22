import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesEntry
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

def blank {S : Slot 2} (gt : 3 < S.arity) (q : Program 1) :
    Procedure S [] (oldSites q (Term.zero (n := 2))) := by
  let H := Formula.eq (size (.zero : Term 2)) .zero
  have e : Procedure S [] (H.subst Term.var) :=
    .fixed Term.var sizeNil (Nat.lt_of_lt_of_le (by decide : formulaPeak H < 4) gt)
  rw [Formula.subst_var] at e
  exact .chainEq gt (.binary gt (Inputs.check (Archive.Entries.step (oldTest q))) e
    (.small gt (.refl _))) (.small gt (emptyPass _ _))

def extendRule {S : Slot 2} (room : SeedRoom k S) (q : Program 1) :
    Procedure S [] (.imp (oldSites q (.var (n := 2) 0))
      (.imp (Provenance.prior q (.var 1)) (oldSites q (snoc (.var 0) (.var 1))))) :=
  .impIntro (.impIntro (Entries.extendLog room (oldTest q) _ _ .zero
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def priorRule {S : Slot 2} (gt : 3 < S.arity) (raw adm : Program 1) :
    Procedure S [] (.imp (LaunchProof.facts k (.var (n := 2) 1))
      (Provenance.prior (Mode.Screen.site k raw adm) (.var 1))) := by
  let x := Term.var (n := 2) 1
  let Γ := [LaunchProof.facts k x]
  have h : Procedure S Γ (LaunchProof.facts k x) := .logical (.premise .zero)
  have no : Procedure S Γ (Mode.Screen.extraRow x).neg :=
    .impElim (.small gt (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
      (.conjLeft (.logical (.premise .zero))))))) h.conjLeft
  exact .impIntro (.chainEq gt (Mode.Screen.fixedSite gt k raw adm no h.conjRight.conjLeft)
    h.conjRight.conjRight)

theorem fits {S : Slot 2} (room : ScreenRoom k S) :
    formulaPeak (LaunchProof.facts k (.var (n := 2) 1)) < S.arity := by
  have h := SeedPrior.inspectSmall _ _ room.wide room.fallback
  unfold LaunchProof.facts InitialProof.claim Inaccessible.Induction.Provenance.prior
  rw [formulaPeak]
  refine Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le (by decide) room.wide, ?_⟩
  rw [formulaPeak,formulaPeak]
  apply Nat.max_lt.mpr
  refine ⟨Nat.lt_of_lt_of_le (by decide) room.wide, ?_⟩
  apply Nat.max_lt.mpr
  rw [Term.binary,Slot.termPeak]
  exact ⟨Nat.max_lt.mpr ⟨h, Nat.lt_of_lt_of_le (by decide) room.wide⟩,
    Nat.lt_of_lt_of_le (by decide) room.wide⟩

end SeedLaunch

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
