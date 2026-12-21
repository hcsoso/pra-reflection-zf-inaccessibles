import TimeTravelZF.CertificateRouteCargoDirect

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



def trialCycleFormula :=
  let D := z.screenedService k P.guarded rest fallback cmd
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  D.cycled (rise (.var 20)) (rise x) (rise (.var 27))
    (D.loop (rise x) (rise (requestState orig)) (.var 0))


def trialCycleSupply (cap : formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity) :
    Supply (z.exitLayout k P rest fallback cmd orig) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let Q := R.guarded
  let D := w.screenedService k Q rest fallback cmd
  let j := w.withJournal k Q
  let u := j.screenedJournal k Q
  let s := w.frame k Q
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have good := w.guardedFrame k R
  have gt := ((w.bind k Q).room k (frameWidth k)).wide
  have a := s.formulaOk good v.up (w.trialCycleFormula k R rest fallback cmd orig)
  have r := s.trialCycle D gt cap good v (u.opened k) (.var 20) (.var 17) baseState.log
    (requestData orig) (.var 27) (requestState orig) baseState.current
  exact ⟨_,a,r.history (language k)⟩

def directCycleSupply (cap : formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity) :
    Supply (z.screenLayout k P) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let Q := R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have a := (w.frame k Q).formulaOk (w.guardedFrame k R) v (w.cycleFormula k Q)
  exact ⟨_,a,w.screenCycle k R cap⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields