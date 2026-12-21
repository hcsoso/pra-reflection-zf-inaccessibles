import TimeTravelZF.CertificateRouteExitPrice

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

theorem paidScreenFormula (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    let w := z.catalogFields k P
    let R := fullPorts k P
    (z.screenSupply k P rest fallback cmd orig proofs).formula = (w.frame k R.guarded).form (Layout.slotsFor k w.input) receiverCredit := rfl

def paidScreen (cap : formulaPeak chargeLaw < (z.serviceSlot k P).arity)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    (z.screenWithFiles k P rest fallback cmd orig proofs).Paid (z.serviceSlot k P) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact (z.screenSite k P).withPayment (w.frame k R.guarded) (w.guardedFrame k R) (Layout.slotsFor k w.input)
    v receiverAddress rfl (z.screenSupply k P rest fallback cmd orig proofs)
    [] ((creditShape (w.frame k R.guarded) (Layout.slotsFor k w.input)).symm.trans
      (congrArg AnswerCode.Route.Service.Site.previous (z.paidScreenFormula k P rest fallback cmd orig proofs).symm)) cap

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields