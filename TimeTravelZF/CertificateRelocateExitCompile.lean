import TimeTravelZF.CertificateRelocateFixed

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
set_option maxHeartbeats 450000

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

set_option maxHeartbeats 200000

set_option pp.maxSteps 350

def compileExit (xs : List (Supply (z.exitLayout k (responsePorts k P) rest fallback cmd orig)))
    (S : Site (Supply.expand (z.exitLayout k (responsePorts k P) rest fallback cmd orig)
      (z.certifiedFiles k P rest fallback cmd orig xs)))
    (paid : S.Paid (z.serviceSlot k (responsePorts k P)))
    (ok : Admissible localInputs ((selected k z P).exitSlots k)
      (layer (z.exitLayout k (responsePorts k P) rest fallback cmd orig)))
    (cert : S.fact ((z.serviceSlot k (responsePorts k P)).form ((selected k z P).exitSlots k)
      ((selected k z P).certificateFormula k (fullPorts k (responsePorts k P)) rest fallback cmd orig)))
    (res : Resources S k (Trip.patch paid ((z.serviceSlot k (responsePorts k P)).plug
      ((selected k z P).exitSlots k)
      ((selected k z P).exitMap k (fullPorts k (responsePorts k P)) rest fallback cmd orig))))
    (no : S.fact ((chosen (Ξ := localInputs) k z P rest fallback cmd).denial.atArgs (trialArgs k z P))) :=
  let Q := responsePorts k P
  let R := fullPorts k Q
  let w := selected k z P
  let D := w.screenedService k R.guarded rest fallback cmd
  let files := z.certifiedFiles k P rest fallback cmd orig xs
  let cap := z.roomAt k P
  let headroom : headerWidth k ≤ (z.serviceSlot k Q).arity :=
    Nat.le_trans (frameHeader k) (w.frameSize k R.guarded)
  issuedTrialFixed k orig (B := z.exitLayout k Q rest fallback cmd orig) files
    (S := S) (s := z.serviceSlot k Q) (v := w.exitSlots k) (q := trialArgs k z P)
    D rfl (chosen k z P rest fallback cmd) paid ok
    cap.2.1 (z.responseRoom k P).issue headroom cap.2.2
    (w.certificateFormula k R rest fallback cmd orig) (w.exitMap k R rest fallback cmd orig)
    rfl rfl cert (trialValid k z P rest fallback cmd orig) (trialStart k z P)
    (trialInput k z P) (w.cost k R.guarded) rfl (trialPrice k z P) (trialTable k z P) no
    res


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields