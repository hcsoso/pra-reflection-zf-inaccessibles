import TimeTravelZF.CertificateSessionMinimumSeedRecordLedgerFunds
import TimeTravelZF.CertificateSessionMinimumSeedRecordDelivery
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
set_option maxHeartbeats 100000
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
open Template (Row pairMove)
open TreeScan.Travel (mem)
open Walk (Action)
variable (books : z.recordBegin k P rest fallback T a σ)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open AnswerCode.Route.Service.Site
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

private def recordTriple {B : AnswerCode.Route.Compiler.Layout} (root : Site B)
    (pre : List (Supply B)) (x y z a b c : Supply B) :
    let S := Supply.add root (pre ++ x :: y :: z :: [a,b,c])
    S.fact (Supply.lift a) × S.fact (Supply.lift b) × S.fact (Supply.lift c) :=
  threeAfter root pre [x,y,z] a b c

private def recordAccess {B : AnswerCode.Route.Compiler.Layout} (root : Site B)
    (pre : List (Supply B)) (x y z : Supply B) (xs : List (Supply B)) :
    (Supply.add root (pre ++ x :: y :: z :: xs)).fact (Supply.lift z) :=
  savedAccess root pre [x,y] xs z

attribute [local irreducible] recordSite recordCertificate recordDenial recordPrefix

def recordRows :=
  recordTriple (z.recordSite k P rest fallback T a σ v) (z.recordPrefix k P rest fallback T a σ v books)
    (z.recordCertificate k P rest fallback T a σ v) (z.recordDenial k P rest fallback T a σ v)
    (z.recordCopy k P rest fallback T a σ v) (z.recordCash k P rest fallback T a σ v books)
    (z.recordScreened k P rest fallback T a σ v) (z.recordLedger k P rest fallback T a σ v books)

def recordRecords :=
  let M := modePorts k (launchPorts k P T.scan)
  let Q := firstPorts k P T
  let w := selected k z M
  let R := fullPorts k Q
  let ys := z.recordCopy k P rest fallback T a σ v :: z.recordExtra k P rest fallback T a σ v books
  let files := z.recordFiles k P rest fallback T a σ v books ys
  let S := Supply.add (z.recordSite k P rest fallback T a σ v) files
  let r := z.recordIssued k P rest fallback T a σ v books h ys
  let rows := z.recordRows k P rest fallback T a σ v books
  let s := w.frame k R.guarded
  let ok := w.guardedFrame k R
  let val := z.recordFrameOk k P rest fallback T a σ v h
  let l := z.seedLog k P rest fallback T a
  let test := Mode.Screen.ordinary k (w.rawAt k R.guarded)
  let gate := w.screenAt k R.guarded
  let cash := across s ok (extend σ) val (solvent test l)
  let sites := across s ok (extend σ) val (oldSites gate l)
  let f := z.recordArguments k P rest fallback T a
  let ν := (z.serviceSlot k Q).plug (recordSlots σ) f
  mappedRecords k S (z.serviceSlot k Q) (recordSlots σ) f l rfl test gate
    (w.cost k R.guarded) (w.scanAt k R.guarded)
    (chosen (Ξ := localInputs) k z M rest fallback (.zero 2)).guard
    (z.recordCycleFormula k P rest fallback T a) rfl
    (Row.cast rows.1 cash) (Row.cast rows.2.1 sites)
    (Row.cast rows.2.2 (z.recordLogMove k P rest fallback T a σ v books h)) r.records
    (z.selectedRecords k M rest fallback (.zero 2) S ν)

def recordSavedRow (xs : List (Supply (z.recordLayout k P rest fallback T a σ v))) :
    let Q := firstPorts k P T
    let files := z.recordFiles k P rest fallback T a σ v books (z.recordCopy k P rest fallback T a σ v :: xs)
    (Supply.add (z.recordSite k P rest fallback T a σ v) files).fact
      ((z.serviceSlot k Q).form (recordSlots σ) (z.recordCopyFormula k P rest fallback T a)) := by
  intro Q files
  let M := modePorts k (launchPorts k P T.scan)
  let w := selected k z M
  let R := fullPorts k Q
  let root := z.recordSite k P rest fallback T a σ v
  let s := w.frame k R.guarded
  let pre := z.recordPrefix k P rest fallback T a σ v books
  let row := recordAccess root pre (z.recordCertificate k P rest fallback T a σ v)
    (z.recordDenial k P rest fallback T a σ v) (z.recordCopy k P rest fallback T a σ v) xs
  let valid := z.recordFrameOk k P rest fallback T a σ v h
  let h := across s (w.guardedFrame k R) (extend σ) valid (z.recordCopyFormula k P rest fallback T a)
  exact Row.cast row h

theorem recordReceiver :
    receiverAddress.subst (z.recordArguments k P rest fallback T a) = seedAddress := by
  unfold receiverAddress
  rw [Trip.subAddress]
  rfl

theorem recordCopyShape :
    z.recordCopyFormula k P rest fallback T a =
      (Frozen.Transit.copied k).subst (z.recordArguments k P rest fallback T a) := by
  unfold recordCopyFormula recordArguments
  rfl


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
