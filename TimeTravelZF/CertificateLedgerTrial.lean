import TimeTravelZF.CertificateLedgerMap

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

def trialExtra :=
  let Q := responsePorts k P
  [z.exitCash k Q rest fallback cmd orig,z.exitScreened k Q rest fallback cmd orig,
    z.exitLedger k Q rest fallback cmd orig]

def trialRows :=
  let Q := responsePorts k P
  let root := z.exitSite k Q rest fallback cmd orig
  let pre := z.exitPrefix k P rest fallback cmd orig
  let mid := [z.certificateSupply k Q rest fallback cmd orig,exitDenial k z P rest fallback cmd orig,
    z.trialSaved k P rest fallback cmd orig]
  threeAfter root pre mid (z.exitCash k Q rest fallback cmd orig)
    (z.exitScreened k Q rest fallback cmd orig) (z.exitLedger k Q rest fallback cmd orig)

def trialRecords :=
  let Q := responsePorts k P
  let w := selected k z P
  let R := fullPorts k Q
  let ys := z.trialSaved k P rest fallback cmd orig :: z.trialExtra k P rest fallback cmd orig
  let files := z.certifiedFiles k P rest fallback cmd orig ys
  let S := Supply.add (z.exitSite k Q rest fallback cmd orig) files
  let r := z.exitIssued k P rest fallback cmd orig ys
  let rows := z.trialRows k P rest fallback cmd orig
  let s := w.frame k R.guarded
  let ok := w.guardedFrame k R
  let v := z.exitFrameOk k Q rest fallback cmd orig
  let l := w.exitLog k R rest fallback cmd orig
  let test := Mode.Screen.ordinary k (w.rawAt k R.guarded)
  let gate := w.screenAt k R.guarded
  let cash := across s ok (w.liftedSlots k) v (solvent test l)
  let sites := across s ok (w.liftedSlots k) v (oldSites gate l)
  let f := w.trialArguments k R rest fallback cmd orig
  let ν := (z.serviceSlot k Q).plug (w.exitSlots k) f
  mappedRecords k S (z.serviceSlot k Q) (w.exitSlots k) f l rfl test gate
    (w.cost k R.guarded) (w.scanAt k R.guarded)
    (chosen (Ξ := localInputs) k z P rest fallback cmd).guard
    (w.trialCycleFormula k R rest fallback cmd orig) rfl
    (Row.cast rows.1 cash) (Row.cast rows.2.1 sites)
    (Row.cast rows.2.2 (z.exitLogMove k P rest fallback cmd orig)) r.records
    (z.selectedRecords k P rest fallback cmd S ν)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields