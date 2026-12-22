import TimeTravelZF.CertificateScanTableFilteredTrial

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

open ScanTable.FixedLookup

structure SetCheck (s : Slot 2) : Prop where
  ok : formulaPeak (noSets (.var (n := 31) 0)) < s.arity
structure RestoreCheck (s : Slot 2) : Prop where
  ok : formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < s.arity

def setCheck : Capacity SetCheck := by derive_capacity
def restoreCheck : Capacity RestoreCheck := by derive_capacity
def setWidth := setCheck.width
def setPorts (P : Ports) : Ports := { P with minimumArity := max P.minimumArity setWidth }
def lookupWidth (d : Nat) :=
  max (max d setWidth) restoreCheck.width

theorem setFits (a : Term 2) :
    let Q := responsePorts k (Codes.withScan (setPorts P) a)
    let w := selected k z (Codes.withScan (setPorts P) a)
    setWidth ≤ (w.frame k (fullPorts k Q).guarded).arity := by
  have p := Nat.le_trans (Nat.le_max_right P.minimumArity setWidth) (Nat.le_max_left _ lastCapacity.width)
  have b := Nat.le_trans p (Nat.le_max_left _ (responseCapacity k).width)
  have d := Nat.le_trans b (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have e := Nat.le_trans d (Nat.le_max_left _ (screenCapacity k).width)
  have h := Nat.le_trans e (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem innerSetFits (d : Nat) : setWidth ≤ (reader c (lookupWidth d)).arity :=
  Nat.le_trans (Nat.le_max_right d setWidth)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem restoreFits (d : Nat) : RestoreCheck (reader c (lookupWidth d)) :=
  restoreCheck.fits _ (Nat.le_trans (Nat.le_max_right (max d setWidth) restoreCheck.width)
    (Nat.le_max_right required.width (lookupWidth d)))

def checkedFiltered (extra : Nat) :=
  let d := lookupWidth extra
  let a := ScanTable.FixedLookup.scan c d
  let Q := responsePorts k (Codes.withScan (setPorts P) a)
  let R := fullPorts k Q
  let w := selected k z (Codes.withScan (setPorts P) a)
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  let fit := z.lastFits k (setPorts P) a
  let rd := sufficient c d
  (w.frame k R.guarded).filteredTrial D (w.sessionRoom k (reserveScreen (receiverPorts k Q) k))
    fit.scan (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) (u.opened k)
    (Slot.trialReady D (.var 20) (.var 17) baseState.current) x (.var 27) (requestState orig)
    (reader c d) (ScanTable.FixedLookup.valid c d) rd.room (tailRule c d) (top c d)
    fit.fits rd.fits (z.sameScanner k (setPorts P) a (ScanTable.FixedLookup.checked c d))
    (setCheck.fits _ (z.setFits k P a)).ok (setCheck.fits _ (innerSetFits c extra)).ok
    (restoreFits c extra).ok

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
