import TimeTravelZF.CertificateRecordUse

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
set_option maxHeartbeats 180000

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



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

set_option pp.maxSteps 320
set_option maxHeartbeats 140000


def directActive
    (proofs : (selected k z P).screenCases k (fullPorts k (responsePorts k P)) rest fallback cmd orig)
    (xs : List (Supply (z.screenLayout k (responsePorts k P)))) :=
  z.screenFromRow k (responsePorts k P) (z.responseRoom k P)
    (z.directFiles k P rest fallback cmd orig proofs (z.directSaved k P :: xs))
    (z.directSavedRow k P rest fallback cmd orig proofs xs)

def trialActive (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig))) :=
  z.trialFromRow k (responsePorts k P) rest fallback cmd orig (z.responseRoom k P)
    (z.certifiedFiles k P rest fallback cmd orig (z.trialSaved k P rest fallback cmd orig :: xs))
    (z.trialSavedRow k P rest fallback cmd orig xs)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields