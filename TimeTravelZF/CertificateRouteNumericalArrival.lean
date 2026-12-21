import TimeTravelZF.CertificateRouteTrialSource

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



variable (wide : 3 < (z.serviceSlot k P).arity)

theorem trialFormulaEq :
    let w := z.catalogFields k P
    let R := fullPorts k P
    (z.trialSupply k P rest fallback cmd orig wide).formula =
      (w.frame k R.guarded).form (w.liftedSlots k)
        ((Frozen.Transit.before k).subst (w.exitMap k R rest fallback cmd orig)) := rfl

def trialFiles (xs : List (Supply (z.exitLayout k P rest fallback cmd orig))) :=
  z.paymentSupply k P rest fallback cmd orig :: z.trialSupply k P rest fallback cmd orig wide ::
    z.balanceSupply k P rest fallback cmd orig :: z.archiveSupply k P rest fallback cmd orig :: xs

def numericalArrival (xs : List (Supply (z.exitLayout k P rest fallback cmd orig)))
    (room : Trip.cost k ≤ (z.serviceSlot k P).arity) :
    Trip.Arrival (Supply.add (z.exitSite k P rest fallback cmd orig)
      (z.trialFiles k P rest fallback cmd orig wide xs)) (z.serviceSlot k P) k := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let t := w.exitAddress k R rest fallback cmd orig
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  have a : Template.Standard.Admissible AnswerCode.Route.Compiler.Layout.localInputs
      (Pattern.replace ρ (w.liftedSlots k)) (AnswerCode.Route.Service.Site.W
        (z.exitLayout k P rest fallback cmd orig)) := by
    rw [liftedSlots,Pattern.substExtend]
    exact v.up
  exact Trip.arriveTrial (z.exitSite k P rest fallback cmd orig) k
    (w.frame k R.guarded) (w.guardedFrame k R) (w.liftedSlots k)
    a (w.exitMap k R rest fallback cmd orig) t (w.exitTree k R rest fallback cmd orig) rfl
    (z.paymentSupply k P rest fallback cmd orig) (z.trialSupply k P rest fallback cmd orig wide)
    (z.balanceSupply k P rest fallback cmd orig :: z.archiveSupply k P rest fallback cmd orig :: xs)
    ((paymentShape (w.frame k R.guarded) (w.liftedSlots k) t).symm.trans
      (congrArg AnswerCode.Route.Service.Site.previous (z.paidExitFormula k P rest fallback cmd orig).symm))
    (congrArg AnswerCode.Route.Service.Site.previous
      (z.trialFormulaEq k P rest fallback cmd orig wide).symm) room

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields