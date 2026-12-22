import TimeTravelZF.CertificateScanTableTrial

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

open Slot (ScanRoom)

def scanTableCapacity : Capacity ScanRoom := by derive_capacity

def scanTablePorts (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity scanTableCapacity.width }

theorem scanTableRoom :
    let Q := responsePorts k (scanTablePorts P)
    ScanRoom ((selected k z (scanTablePorts P)).frame k (fullPorts k Q).guarded) := by
  have a := Nat.le_max_right P.minimumArity scanTableCapacity.width
  have b := Nat.le_trans a (Nat.le_max_left _ (responseCapacity k).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have d := Nat.le_trans c (Nat.le_max_left _ (screenCapacity k).width)
  have e := Nat.le_trans d (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact scanTableCapacity.fits _ (Nat.le_trans e (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

def checkedScanRoot (f l : Term 31) :=
  let Q := responsePorts k (scanTablePorts P)
  let R := fullPorts k Q
  let w := selected k z (scanTablePorts P)
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  (w.frame k R.guarded).scannerTrial D (w.sessionRoom k (reserveScreen (receiverPorts k Q) k))
    (z.scanTableRoom k P) (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) (u.opened k)
    (Slot.trialReady D (.var 20) (.var 17) baseState.current) x (.var 27) (requestState orig) f l

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
