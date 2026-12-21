
import TimeTravelZF.CertificateCeilingTrial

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
set_option maxHeartbeats 350000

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




open Admission.Verify.Ceiling (HeaderBound physical physicalAt plugCost align plugged)
open AnswerCode.Route.Service (rootWidth)
open AnswerCode.Route.Compiler.Layout (localInputs)


def screenBudgetBound
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k P))) (h : Trip.cost k ≤ (z.serviceSlot k P).arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let q := z.forwardScreen k P rest fallback cmd orig cp cap proofs xs h room
    HeaderBound localInputs k (layer (z.screenLayout k P)) (q.arrival.trip.slots 0 0)
      ((w.input 4).subst ρ) := by
  let w := z.catalogFields k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact HeaderBound.direct k w.input 2 (v.valid 2 20)

def trialHeader (wide : 3 < (z.serviceSlot k P).arity)
    (xs : List (Supply (z.exitLayout k P rest fallback cmd orig)))
    (h : Trip.cost k ≤ (z.serviceSlot k P).arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k P).arity)
    (peak : Slot.termPeak (Admission.Verify.Ceiling.physical k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let q := z.forwardTrial k P rest fallback cmd orig cp cap wide xs h room
    HeaderBound localInputs k (layer (z.exitLayout k P rest fallback cmd orig))
      (q.arrival.trip.slots 0 0) (Pattern.replace ρ (w.liftedSlots k) 2 21) := by
  let w := z.catalogFields k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  have a : Template.Standard.Admissible localInputs (Pattern.replace ρ (w.liftedSlots k))
      (AnswerCode.Route.Service.Site.W (z.exitLayout k P rest fallback cmd orig)) := by
    rw [liftedSlots,Pattern.substExtend]
    exact v.up
  exact z.trialBound k P rest fallback cmd orig (Pattern.replace ρ (w.liftedSlots k) 2)
    (a.valid 2 21) peak

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields