import TimeTravelZF.CertificateRouteAccess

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


def paymentSupply : Supply (z.exitLayout k P rest fallback cmd orig) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let t := w.exitAddress k R rest fallback cmd orig
  let S := w.frame k R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have h := S.formulaOk (w.guardedFrame k R) v.up (numberCost t)
  exact ⟨_,h,z.exitCredit k P rest fallback cmd orig⟩

def balanceSupply : Supply (z.exitLayout k P rest fallback cmd orig) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let log := w.exitLog k R rest fallback cmd orig
  let S := w.frame k R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have h := S.formulaOk (w.guardedFrame k R) v.up (solvent (w.ordinaryAtFrame k R.guarded) log)
  exact ⟨_,h,z.logSolvent k P rest fallback cmd orig⟩

def archiveSupply : Supply (z.exitLayout k P rest fallback cmd orig) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let log := w.exitLog k R rest fallback cmd orig
  let S := w.frame k R.guarded
  let q := w.ordinaryAtFrame k R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have ok := w.guardedFrame k R
  have h := allOk (arrowOk (S.formulaOk ok v.up.up (mem (rise log) (.var 0)))
    (arrowOk (S.formulaOk ok v.up.up (prior q (.var 0)).neg) raisedAnswerOk))
  exact ⟨_,h,z.logArchive k P rest fallback cmd orig⟩

def screenSupply
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    Supply (z.screenLayout k P) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let S := w.frame k R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have h := S.formulaOk (w.guardedFrame k R) v receiverCredit
  exact ⟨_,h,z.screenCredit k P rest fallback cmd orig proofs⟩

def exitSupplies := [z.paymentSupply k P rest fallback cmd orig,
  z.balanceSupply k P rest fallback cmd orig,z.archiveSupply k P rest fallback cmd orig]

def exitWithFiles := Supply.add (z.exitSite k P rest fallback cmd orig)
  (z.exitSupplies k P rest fallback cmd orig)

def screenWithFiles
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :=
  Supply.add (z.screenSite k P) [z.screenSupply k P rest fallback cmd orig proofs]

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields