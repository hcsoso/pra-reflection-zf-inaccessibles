import TimeTravelZF.CertificateRouteNumericalArrival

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




def useNumericalArrival (wide : 3 < (z.serviceSlot k P).arity)
    (xs : List (Supply (z.exitLayout k P rest fallback cmd orig)))
    (finish : let S := Supply.add (z.exitSite k P rest fallback cmd orig)
                (z.trialFiles k P rest fallback cmd orig wide xs)
              Trip.Arrival S (z.serviceSlot k P) k → S.result)
    (cap : Trip.cost k ≤ (z.serviceSlot k P).arity) :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0) bottom :=
  Supply.finish (z.exitSite k P rest fallback cmd orig)
    (z.trialFiles k P rest fallback cmd orig wide xs)
    (finish (z.numericalArrival k P rest fallback cmd orig wide xs cap))
    (z.exitAnswer k P rest fallback cmd orig)

def useDirectArrival
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k P)))
    (finish : let S := Supply.add (z.screenSite k P)
                (z.screenSupply k P rest fallback cmd orig proofs :: z.sourceSupply k P :: xs)
              Trip.Arrival S (z.serviceSlot k P) k → S.result)
    (cap : Trip.cost k ≤ (z.serviceSlot k P).arity) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  Supply.finish (z.screenSite k P)
    (z.screenSupply k P rest fallback cmd orig proofs :: z.sourceSupply k P :: xs)
    (finish (z.directArrival k P rest fallback cmd orig proofs xs cap))
    (z.screenAnswer k P rest fallback cmd orig proofs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields