import TimeTravelZF.CertificateRouteFiles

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
set_option maxHeartbeats 4000000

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


def exitUseFiles (r : (z.exitWithFiles k P rest fallback cmd orig).result) :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0) bottom :=
  Supply.finish (z.exitSite k P rest fallback cmd orig) (z.exitSupplies k P rest fallback cmd orig)
    r (z.exitAnswer k P rest fallback cmd orig)

def screenUseFiles
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig)
    (r : (z.screenWithFiles k P rest fallback cmd orig proofs).result) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  Supply.finish (z.screenSite k P) [z.screenSupply k P rest fallback cmd orig proofs]
    r (z.screenAnswer k P rest fallback cmd orig proofs)

def paymentInside :
    (z.exitWithFiles k P rest fallback cmd orig).fact
      (Supply.lift (z.paymentSupply k P rest fallback cmd orig)) :=
  Supply.access (z.exitSite k P rest fallback cmd orig)
    [] [z.balanceSupply k P rest fallback cmd orig,z.archiveSupply k P rest fallback cmd orig]
    (z.paymentSupply k P rest fallback cmd orig)

def balanceInside :
    (z.exitWithFiles k P rest fallback cmd orig).fact
      (Supply.lift (z.balanceSupply k P rest fallback cmd orig)) :=
  Supply.access (z.exitSite k P rest fallback cmd orig)
    [z.paymentSupply k P rest fallback cmd orig] [z.archiveSupply k P rest fallback cmd orig]
    (z.balanceSupply k P rest fallback cmd orig)

def archiveInside :
    (z.exitWithFiles k P rest fallback cmd orig).fact
      (Supply.lift (z.archiveSupply k P rest fallback cmd orig)) :=
  Supply.access (z.exitSite k P rest fallback cmd orig)
    [z.paymentSupply k P rest fallback cmd orig,z.balanceSupply k P rest fallback cmd orig] []
    (z.archiveSupply k P rest fallback cmd orig)

def screenInside
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    (z.screenWithFiles k P rest fallback cmd orig proofs).fact
      (Supply.lift (z.screenSupply k P rest fallback cmd orig proofs)) :=
  Supply.access (z.screenSite k P) [] [] (z.screenSupply k P rest fallback cmd orig proofs)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields