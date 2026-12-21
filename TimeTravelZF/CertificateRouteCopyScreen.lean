import TimeTravelZF.CertificateRouteCopyAttach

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
set_option maxHeartbeats 90000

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




variable (cp : formulaPeak (Frozen.Transit.copyLaw k) < (z.serviceSlot k P).arity)
variable (cap : formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity)

theorem directCopyShape :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    (z.directCopySupply k P cp).formula =
      (w.frame k Q).form (Layout.slotsFor k w.input) (Frozen.Transit.copied k) := rfl

theorem trialCopyShape :
    let w := z.catalogFields k P
    let R := fullPorts k P
    (z.trialCopySupply k P rest fallback cmd orig cp).formula =
      (w.frame k R.guarded).form (w.liftedSlots k) (w.trialCopyFormula k R rest fallback cmd orig) := rfl

def forwardScreen
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k P))) (h : Trip.cost k ≤ (z.serviceSlot k P).arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let S := Supply.add (z.screenSite k P) (z.screenSupply k P rest fallback cmd orig proofs ::
      z.sourceSupply k P :: z.directCycleSupply k P cap :: z.directCopySupply k P cp :: xs)
    Trip.Forwarded S (z.serviceSlot k P) k
      (Trip.twice (Pattern.replace ρ (Layout.slotsFor k w.input))) (w.cycleFormula k Q) (Frozen.Transit.copied k) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact Trip.attach (z.screenSite k P) (w.frame k R.guarded) (w.guardedFrame k R)
    (Layout.slotsFor k w.input) v (Frozen.Transit.copied k)
    [z.screenSupply k P rest fallback cmd orig proofs,z.sourceSupply k P,z.directCycleSupply k P cap]
    (z.directCopySupply k P cp)
    xs (z.directCopyShape k P cp)
    (z.directDelivery k P rest fallback cmd orig cap proofs (z.directCopySupply k P cp :: xs) h) room

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields