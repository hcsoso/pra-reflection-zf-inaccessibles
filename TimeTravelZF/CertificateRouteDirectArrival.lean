import TimeTravelZF.CertificateRouteTripArrival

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


theorem sourceFormulaEq :
    let w := z.catalogFields k P
    let R := fullPorts k P
    (z.sourceSupply k P).formula =
      (w.frame k R.guarded).form (Layout.slotsFor k w.input) (Trip.screenInputs k) := rfl

def transitPorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (Trip.cost k) }

theorem transitFits :
    Trip.cost k ≤ (z.serviceSlot k (transitPorts k P)).arity := by
  have q := Nat.le_max_right P.minimumArity (Trip.cost k)
  have a := Nat.le_trans q (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans c (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

variable (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig)
def directArrival (xs : List (Supply (z.screenLayout k P)))
    (room : Trip.cost k ≤ (z.serviceSlot k P).arity) :
    Trip.Arrival (Supply.add (z.screenSite k P)
      (z.screenSupply k P rest fallback cmd orig proofs :: z.sourceSupply k P :: xs))
      (z.serviceSlot k P) k := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact Trip.arrive (z.screenSite k P) k (w.frame k R.guarded) (w.guardedFrame k R)
    (Layout.slotsFor k w.input) v rfl (z.screenSupply k P rest fallback cmd orig proofs)
    (z.sourceSupply k P) xs
    ((creditShape (w.frame k R.guarded) (Layout.slotsFor k w.input)).symm.trans
      (congrArg AnswerCode.Route.Service.Site.previous
        (z.paidScreenFormula k P rest fallback cmd orig proofs).symm))
    (congrArg AnswerCode.Route.Service.Site.previous (z.sourceFormulaEq k P).symm) room

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields