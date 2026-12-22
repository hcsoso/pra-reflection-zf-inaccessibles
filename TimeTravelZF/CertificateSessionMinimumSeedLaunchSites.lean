import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesCharge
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

def prior {S : Slot 2} (gt : 3 < S.arity) (raw gate : Program 1) :
    Procedure S [] (.imp (identity (.var (n := 2) 1)) (.imp (.eq (.unary gate (.var 1)) .one)
      (Provenance.prior (Mode.Screen.site k raw gate) (.var 1)))) := by
  let t := Term.var (n := 2) 1
  let p := Mode.Screen.site k raw gate
  let Γ := [Formula.eq (.unary gate t) .one, identity t]
  have h : Procedure S Γ (identity t) := .logical (.premise (.succ .zero))
  have tail := ((Loaded.ArithmeticSeed.NumericalReply.Checked.choose (S := S)
    gt (Frozen.addressOf t) (kind t) (.unary p t)).impElim h.conjRight.conjLeft).impElim h.conjRight.conjRight
  have selected := Mode.Screen.onBranch gt (Mode.Screen.numericalRead gt t)
    gate (Mode.Screen.ordinary k raw) h.conjLeft
  exact .impIntro (.impIntro (.chainEq gt (.small gt (Entries.testEval p t))
    (.chainEq gt tail (.chainEq gt selected (.logical (.premise .zero))))))

def ticket (compat : HistoryRow (language k) hypotheses width
      (((z.seedFields k P T).launching k).tail 0) (level z k))
    (sg : HistoryRow (language k) hypotheses width
      (((z.seedFields k P T).launching k).tail 0) (signed z k)) :
    HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      (admitted z k P rest fallback T) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let R := (fullPorts k Q).guarded
  let S := w.frame k R
  let G := (z.seedFields k P T).launching k
  let ok := w.guardedFrame k (fullPorts k Q)
  have gt : 3 < S.arity := (w.screenRoom k (receiverPorts k Q)).wide
  let v := SeedInput.withFormulaOk z k
  let b := Pattern.exprProof _ (v.valid 0) (SeedInput.oldLog k)
  let y := rootOk z k
  let τ := direct (args (before z k) (present z k))
  let l := Template.Standard.applyFixed v G (detail k)
  let A := identity (.var (n := 2) 1)
  have facts : HistoryRow (language k) hypotheses width (G.tail 0) (Pattern.form τ A) :=
    HistoryRow.apply (l.history _) sg
  have u := facts.cast (S.staticForm τ A (Nat.lt_of_lt_of_le (by decide : formulaPeak A < 4) gt))
  have e : S.compiled hypotheses w.admission (w.siteAtFrame k R) :=
    (w.siteBinding k (frameWidth k) R).symmEq
  have gate := (marked z k w G compat sg).cast (Admission.Verify.yesMove gt e (present z k))
  let r := (prior k gt (w.rawAt k R) (w.siteAtFrame k R)).run ok (validArgs b y) G
  exact HistoryRow.apply (HistoryRow.apply (r.history _) u) gate

end SeedLaunch
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
def launchSites (compat : HistoryRow (language k) hypotheses width
      (((z.seedFields k P T).launching k).tail 0) (SeedLaunch.level z k))
    (sg : HistoryRow (language k) hypotheses width
      (((z.seedFields k P T).launching k).tail 0) (SeedLaunch.signed z k)) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
      ((z.seedFrame k P T).form (z.physicalSlots k) (oldSites D.site (.var 10))) :=
  z.launchSitesOfTicket k P rest fallback T (SeedLaunch.ticket z k P rest fallback T compat sg)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
