import TimeTravelZF.CertificateArchiveSites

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


def activeScreen
    (addressRoom : Slot.termPeak receiverAddress < (z.serviceSlot k P).arity)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k P))) (h : Trip.cost k ≤ (z.serviceSlot k P).arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let S := Supply.add (z.screenSite k P) (z.screenSupply k P rest fallback cmd orig proofs ::
      z.sourceSupply k P :: z.directCycleSupply k P cap :: z.directCopySupply k P cp :: xs)
    Trip.Forwarded S (z.serviceSlot k P) k
      (Trip.twice (Pattern.replace ρ (Layout.slotsFor k w.input))) (w.cycleFormula k Q) (Frozen.Transit.copied k) ×
    S.Active k (Trip.twice (Pattern.replace ρ (Layout.slotsFor k w.input))) := by
  let S := Supply.add (z.screenSite k P) (z.screenSupply k P rest fallback cmd orig proofs ::
    z.sourceSupply k P :: z.directCycleSupply k P cap :: z.directCopySupply k P cp :: xs)
  let w := z.catalogFields k P
  let R := fullPorts k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  let q := z.forwardScreen k P rest fallback cmd orig cp cap proofs xs h room
  exact (q,S.activateDirect (w.frame k R.guarded) (w.guardedFrame k R)
    (Layout.slotsFor k w.input) v rfl cp addressRoom q.copied)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields