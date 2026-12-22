import TimeTravelZF.CertificateScanTableLookupWidth

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 450000

open Template (HistoryRow Row pairMove)
open FamilyCode (presence inner)
open Walk (Action)
open Inaccessible.Induction (language)
open TreeScan.Travel (mem)


open Template.Standard (skip)
open Pattern (extend)
open PRA.Specialize
open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {g : Term 2}

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)




open AnswerCode.Route.Service (Site)

open AnswerCode.Route.Service.Site (Supply)


open AnswerCode.Route.Service (chargeLaw needed values body packedFrame ρ)
open AnswerCode.Route.Service.Site (Address)


open AnswerCode.Route.Service.Site



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
set_option maxHeartbeats 250000
set_option pp.maxSteps 310

open ScanTable (LastRoom lastCapacity Codes)
variable (c : Codes)

theorem lastFits (a : Term 2) :
    let Q := responsePorts k (Codes.withScan P a)
    LastRoom ((selected k z (Codes.withScan P a)).frame k (fullPorts k Q).guarded) := by
  have a := Nat.le_max_right P.minimumArity lastCapacity.width
  have b := Nat.le_trans a (Nat.le_max_left _ (responseCapacity k).width)
  have d := Nat.le_trans b (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have e := Nat.le_trans d (Nat.le_max_left _ (screenCapacity k).width)
  have h := Nat.le_trans e (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact lastCapacity.fits _ (Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

open ScanTable.FixedLookup

def checkedLookup (d : Nat) :=
  let a := ScanTable.FixedLookup.scan c d
  let Q := responsePorts k (Codes.withScan P a)
  let R := fullPorts k Q
  let w := selected k z (Codes.withScan P a)
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  let fit := z.lastFits k P a
  let rd := sufficient c d
  (w.frame k R.guarded).installScan D (w.sessionRoom k (reserveScreen (receiverPorts k Q) k))
    fit.scan (w.guardedFrame k R) (Template.Root.fields k width w.symbol) (u.opened k)
    (Slot.trialReady D (.var 20) (.var 17) baseState.current) x (.var 27) (requestState orig)
    (reader c d) (ScanTable.FixedLookup.valid c d) (ScanTable.FixedLookup.program c d)
    (ScanTable.FixedLookup.discharge rd.room (tailRule c d) (top c d) (.var 0))
    fit.fits rd.fits (z.sameScanner k P a (ScanTable.FixedLookup.checked c d))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
