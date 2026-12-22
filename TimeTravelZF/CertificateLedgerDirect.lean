import TimeTravelZF.CertificateLedgerTransport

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

def threeAfter {B : AnswerCode.Route.Compiler.Layout} (root : Site B)
    (pre mid : List (Supply B)) (a b c : Supply B) :
    let S := Supply.add root (pre ++ (mid ++ [a,b,c]))
    S.fact (Supply.lift a) × S.fact (Supply.lift b) × S.fact (Supply.lift c) := by
  rw [← List.append_assoc]
  exact threeFacts root (pre ++ mid) a b c []

def screenExtra :=
  let Q := responsePorts k P
  [z.cashSupply k Q,z.sitesSupply k Q,z.ledgerSupply k Q]

def screenRows
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig) :=
  let Q := responsePorts k P
  let root := z.screenSite k Q
  let pre := z.directPrefix k P rest fallback cmd orig proofs
  threeAfter root pre [screenDenial k z P,z.directSaved k P]
    (z.cashSupply k Q) (z.sitesSupply k Q) (z.ledgerSupply k Q)

def screenRecords
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig) :=
  let Q := responsePorts k P
  let w := selected k z P
  let R := fullPorts k Q
  let ys := z.directSaved k P :: z.screenExtra k P
  let files := z.directFiles k P rest fallback cmd orig proofs ys
  let S := Supply.add (z.screenSite k Q) files
  let r := z.screenIssued k P rest fallback cmd orig proofs ys
  let rows := z.screenRows k P rest fallback cmd orig proofs
  let s := w.frame k R.guarded
  let ok := w.guardedFrame k R
  let v := z.screenFrameOk k Q
  let cash := across s ok (Layout.slotsFor k w.input) v
    (solvent (Mode.Screen.ordinary k (w.rawAt k R.guarded)) (.var 10))
  let sites := across s ok (Layout.slotsFor k w.input) v (oldSites (w.screenAt k R.guarded) (.var 10))
  z.selectedRecords k P rest fallback cmd S (w.screenSlots k)
    (Row.cast rows.1 cash) (Row.cast rows.2.1 sites)
    (Row.cast rows.2.2 (z.screenLogMove k P rest fallback cmd)) r.records


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields