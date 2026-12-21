import TimeTravelZF.CertificateRouteIssued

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






def issuePorts (k : Nat) (P : Ports) : Ports :=
  deliveryPorts k {P with minimumArity := max P.minimumArity (formulaPeak (Frozen.Transit.issueLaw k) + 1)}

theorem issueFits :
    formulaPeak (Frozen.Transit.issueLaw k) < (z.serviceSlot k (issuePorts k P)).arity := by
  let m := formulaPeak (Frozen.Transit.issueLaw k) + 1
  have v := Nat.le_trans (Nat.le_max_right P.minimumArity m)
    (Nat.le_max_left _ (deliveryWidth k))
  have a := Nat.le_trans v (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have c := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans c (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

theorem issueDelivery : deliveryWidth k ≤ (z.serviceSlot k (issuePorts k P)).arity :=
  z.deliveryFits k {P with minimumArity := max P.minimumArity (formulaPeak (Frozen.Transit.issueLaw k) + 1)}

def issueDirect
    (proofs : (z.catalogFields k (issuePorts k P)).screenCases k (fullPorts k (issuePorts k P))
      rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (issuePorts k P)))) :=
  let Q := issuePorts k P
  let h := z.deliveryBounds k Q (z.issueDelivery k P)
  (z.directDelivery k Q rest fallback cmd orig h.2.2 proofs xs h.1).issue (z.issueFits k P)

def issueTrial
    (xs : List (Supply (z.exitLayout k (issuePorts k P) rest fallback cmd orig))) :=
  let Q := issuePorts k P
  let h := z.deliveryBounds k Q (z.issueDelivery k P)
  (z.trialDelivery k Q rest fallback cmd orig h.2.2 h.2.1 xs h.1).issue (z.issueFits k P)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields