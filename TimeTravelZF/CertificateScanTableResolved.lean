import TimeTravelZF.CertificateScanTableResolvedTrial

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

open Inaccessible.Induction.Transfer


open ScanTable.FixedLookup.NumberGate (Handler truthRule truthAt sitesWidth)

structure TruthRoom (k : Nat) (s : Slot 2) : Prop where
  rule : formulaPeak (truthRule k Term.var) < s.arity
  fact : formulaPeak (truthAt (.var (n := 31) 0)) < s.arity

def truthRoom (k : Nat) : Capacity (TruthRoom k) := by derive_capacity

def truthPorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (truthRoom k).width }

theorem truthFits (a : Term 2) :
    let Q := responsePorts k (Codes.withScan (setPorts (truthPorts k P)) a)
    let w := selected k z (Codes.withScan (setPorts (truthPorts k P)) a)
    TruthRoom k (w.frame k (fullPorts k Q).guarded) := by
  have i := Nat.le_trans (Nat.le_max_right P.minimumArity (truthRoom k).width)
    (Nat.le_max_left _ setWidth)
  have p := Nat.le_trans i (Nat.le_max_left _ lastCapacity.width)
  have b := Nat.le_trans p (Nat.le_max_left _ (responseCapacity k).width)
  have d := Nat.le_trans b (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have e := Nat.le_trans d (Nat.le_max_left _ (screenCapacity k).width)
  have h := Nat.le_trans e (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact (truthRoom k).fits _ (Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))

def ordinaryWidth (k d : Nat) := max (max d (truthRoom k).width) (sitesWidth + 1)

private theorem readerSpace (d : Nat) :
    d ≤ (reader c (lookupWidth (max d numbersCheck.width))).arity :=
  Nat.le_trans (Nat.le_max_left d numbersCheck.width)
    (Nat.le_trans (Nat.le_max_left _ setWidth)
      (Nat.le_trans (Nat.le_max_left _ restoreCheck.width) (Nat.le_max_right required.width _)))

private theorem fitBoth (d size : Nat) (s : Slot 2)
    (h : max (max d (truthRoom k).width) (size + 1) ≤ s.arity) :
    size < s.arity ∧ TruthRoom k s :=
  ⟨Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_right _ (size + 1)) h), (truthRoom k).fits s
    (Nat.le_trans (Nat.le_max_right d _) (Nat.le_trans (Nat.le_max_left _ _) h))⟩

theorem readerFits (d : Nat) :
    let t := reader c (lookupWidth (max (ordinaryWidth k d) numbersCheck.width))
    sitesWidth < t.arity ∧ TruthRoom k t :=
  fitBoth k d sitesWidth _ (readerSpace c (ordinaryWidth k d))

def checkedResolved (book : Inaccessible.Induction.Transfer.Book) (p : Program 2) (paths : Handler p) (d₀ : Nat) :=
  let additional := ordinaryWidth k d₀
  let extra := max additional numbersCheck.width
  let d := lookupWidth extra
  let a := ScanTable.FixedLookup.scan c d
  let Q := responsePorts k (Codes.withScan (setPorts (truthPorts k P)) a)
  let R := fullPorts k Q
  let w := selected k z (Codes.withScan (setPorts (truthPorts k P)) a)
  let D := w.screenedService k R.guarded rest fallback cmd
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  let fit := z.lastFits k (setPorts (truthPorts k P)) a
  let rd := sufficient c d
  (w.frame k R.guarded).resolvedTrial D (w.sessionRoom k (reserveScreen (receiverPorts k Q) k))
    fit.scan (raw := w.rawAt k R.guarded) (admission := w.siteAtFrame k R.guarded) rfl
    (w.guardedFrame k R) (Template.Root.fields k width w.symbol) (u.opened k)
    (Slot.trialReady D (.var 20) (.var 17) baseState.current) x (.var 27) (requestState orig)
    (reader c d) (ScanTable.FixedLookup.valid c d) rd.room (tailRule c d) (top c d)
    fit.fits rd.fits (z.sameScanner k (setPorts (truthPorts k P)) a (ScanTable.FixedLookup.checked c d))
    (setCheck.fits _ (z.setFits k (truthPorts k P) a)).ok (setCheck.fits _ (innerSetFits c extra)).ok
    (restoreFits c extra).ok (numbersFit c additional).ok
    p (Volume.numbers book k) (keysCovered book k finalSubset) paths (readerFits k c d₀).1
    (z.truthFits k P a).rule (z.truthFits k P a).fact (readerFits k c d₀).2.fact

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
