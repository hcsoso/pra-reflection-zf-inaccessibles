import TimeTravelZF.CertificateSessionMinimumSeedLaunchSitesConditional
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

def sign := Frozen.signs (.var (n := 4) 0)
def identity {n : Nat} (x : Term n) := Formula.conj (Mode.Screen.extraRow x)
  (.conj (.eq (Frozen.addressOf x) .zero) (nonzeroTerm (kind x)))

def rootSource (k : Nat) : Proof [] (.eq (sourceF (rootTicket k)) (.var 0)) :=
  let g := site k
  Provenance.sourceAt 11 k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)

def late (k : Nat) : Proof [] (Frozen.late (rootTicket k)) :=
  let g := site k
  let h := Provenance.keyAt (Δ := []) 11 k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)
  replaceBound h.symmEq (.refl _) (withinSelf _)

def shape (k : Nat) : Proof [sign] (Frozen.signs (sourceF (rootTicket k))) := by
  have e := PRA.under sign (rootSource k)
  have v : Proof [sign] (compatible (sourceF (rootTicket k)) (.var 0)) :=
    .conjIntro (mapOne _ e) (mapOne gradeCode e)
  exact Frozen.passShape v (.logical (.premise .zero))

def accepted (k : Nat) : Proof [] (.imp sign (.imp startPrice
    (.eq (.unary Frozen.arithmeticTest (rootTicket k)) .one))) :=
  .impIntro (.impIntro ((Frozen.pricing _).give (.conjIntro
    (.impElim (PRA.under _ (PRA.under _ (ticketPaid k))) (.logical (.premise .zero)))
    (PRA.under _ (shape k)))))

def detail (k : Nat) : Proof [] (.imp sign (identity (rootTicket k))) := by
  let g := site k
  have fr := Provenance.fieldAt (Δ := []) 11 k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (oldLog k) emptyFrame (.var 0)
  have tag := (mapOne .leftCode fr).eqTrans (pairFields.left _ _)
  have u : Proof [] (nonzeroTerm (kind (rootTicket k))) :=
    .impIntro (.impElim (nodeLive _ _) ((PRA.under _ tag.symmEq).eqTrans (.logical (.premise .zero))))
  let t := Service.Least.Initial.memo k (History.header g).budget (Loaded.keyAtRoot k g)
    (Loaded.marker k g) (Loaded.priorBoard k g) (Loaded.tickAt k g 2) (Loaded.tickAt k g 3)
    (Loaded.field 11 emptyFrame) .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := []) t))))))
  have h := Proof.refl (Δ := []) (rootTicket k)
  have s := Annotation.head (Annotation.tail (Annotation.tail h))
  have addr := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail s)))
  have zero := addr.eqTrans (Annotation.head (Annotation.tail (Annotation.tail pivot)))
  exact .impIntro (.conjIntro (.conjIntro (PRA.under _ (late k)) (shape k))
    (.conjIntro (PRA.under _ zero) (PRA.under _ u)))

end SeedLaunch

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
