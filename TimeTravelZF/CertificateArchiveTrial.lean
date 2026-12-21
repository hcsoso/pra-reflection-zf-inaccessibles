
import TimeTravelZF.CertificateArchiveMapped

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
set_option maxHeartbeats 35000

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



def trialArguments : Fin 29 → Term 30 :=
  let D := z.screenedService k P.guarded rest fallback cmd
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  D.cycleMap (rise (.var 20)) (rise x) (rise (.var 27))
    (D.loop (rise x) (rise (requestState orig)) (.var 0))

theorem trialReceiver :
    receiverAddress.subst (z.trialArguments k P rest fallback cmd orig) =
      z.exitAddress k P rest fallback cmd orig := by
  unfold receiverAddress
  rw [Trip.subAddress]
  exact z.exitTree k P rest fallback cmd orig

theorem copyShape :
    z.trialCopyFormula k P rest fallback cmd orig =
      (Frozen.Transit.copied k).subst (z.trialArguments k P rest fallback cmd orig) := by
  unfold trialCopyFormula trialArguments
  rfl

def activeTrial (addressRoom : Slot.termPeak receiverAddress < (z.serviceSlot k P).arity)
    (wide : 3 < (z.serviceSlot k P).arity)
    (xs : List (Supply (z.exitLayout k P rest fallback cmd orig)))
    (h : Trip.cost k ≤ (z.serviceSlot k P).arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k P).arity) :=
  let w := z.catalogFields k P
  let R := fullPorts k P
  let S := Supply.add (z.exitSite k P rest fallback cmd orig)
    (z.trialFiles k P rest fallback cmd orig wide (z.trialCycleSupply k P rest fallback cmd orig cap ::
      z.trialCopySupply k P rest fallback cmd orig cp :: xs))
  let q := z.forwardTrial k P rest fallback cmd orig cp cap wide xs h room
  S.activateMapped (w.frame k R.guarded) (w.guardedFrame k R)
    (w.liftedSlots k) (by
      have v := packedFrame k width w.symbol
      rw [← subInner] at v
      rw [liftedSlots,Pattern.substExtend]
      exact v.up) (w.exitAddress k R rest fallback cmd orig) rfl cp addressRoom
    (w.trialArguments k R rest fallback cmd orig) (w.trialReceiver k R rest fallback cmd orig)
    (w.copyShape k R rest fallback cmd orig) q

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields