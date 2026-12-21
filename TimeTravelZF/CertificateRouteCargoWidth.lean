import TimeTravelZF.CertificateRouteCargoNumerical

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





def deliveryWidth (k : Nat) :=
  max (Trip.cost k) (max 4 (formulaPeak (Dynamic.Cycle.law k) + 1))

def deliveryPorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (deliveryWidth k) }

theorem deliveryFits :
    deliveryWidth k ≤ (z.serviceSlot k (deliveryPorts k P)).arity := by
  have q := Nat.le_max_right P.minimumArity (deliveryWidth k)
  have a := Nat.le_trans q (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans c (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem deliveryBounds (h : deliveryWidth k ≤ (z.serviceSlot k P).arity) :
    Trip.cost k ≤ (z.serviceSlot k P).arity ∧ 3 < (z.serviceSlot k P).arity ∧
      formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity := by
  unfold deliveryWidth at h
  have a := Nat.le_trans (Nat.le_max_right _ _) h
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) h,Nat.le_trans (Nat.le_max_left _ _) a,
    Nat.le_trans (Nat.le_max_right _ _) a⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields