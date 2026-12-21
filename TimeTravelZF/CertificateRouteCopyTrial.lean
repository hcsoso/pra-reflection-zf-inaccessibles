import TimeTravelZF.CertificateRouteCopyScreen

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


def forwardTrial (wide : 3 < (z.serviceSlot k P).arity)
    (xs : List (Supply (z.exitLayout k P rest fallback cmd orig)))
    (h : Trip.cost k ≤ (z.serviceSlot k P).arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let R := fullPorts k P
    let S := Supply.add (z.exitSite k P rest fallback cmd orig)
      (z.trialFiles k P rest fallback cmd orig wide (z.trialCycleSupply k P rest fallback cmd orig cap :: z.trialCopySupply k P rest fallback cmd orig cp :: xs))
    Trip.Forwarded S (z.serviceSlot k P) k
      (Trip.twice (Pattern.replace ρ (w.liftedSlots k))) (w.trialCycleFormula k R rest fallback cmd orig) (w.trialCopyFormula k R rest fallback cmd orig) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  have a : Template.Standard.Admissible AnswerCode.Route.Compiler.Layout.localInputs
      (Pattern.replace ρ (w.liftedSlots k)) (AnswerCode.Route.Service.Site.W
        (z.exitLayout k P rest fallback cmd orig)) := by
    rw [liftedSlots,Pattern.substExtend]
    exact v.up
  exact Trip.attach (z.exitSite k P rest fallback cmd orig) (w.frame k R.guarded) (w.guardedFrame k R)
    (w.liftedSlots k) a (w.trialCopyFormula k R rest fallback cmd orig)
    [z.paymentSupply k P rest fallback cmd orig,z.trialSupply k P rest fallback cmd orig wide,
      z.balanceSupply k P rest fallback cmd orig,z.archiveSupply k P rest fallback cmd orig,z.trialCycleSupply k P rest fallback cmd orig cap]
    (z.trialCopySupply k P rest fallback cmd orig cp) xs
    (z.trialCopyShape k P rest fallback cmd orig cp)
    (z.trialDelivery k P rest fallback cmd orig cap wide
      (z.trialCopySupply k P rest fallback cmd orig cp :: xs) h) room

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields