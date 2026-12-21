
import TimeTravelZF.CertificateJournalSiteList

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
set_option maxHeartbeats 350000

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




variable (cp : formulaPeak (Frozen.Transit.copyLaw k) < (z.serviceSlot k P).arity)
variable (cap : formulaPeak (Dynamic.Cycle.law k) < (z.serviceSlot k P).arity)




open Admission.Verify.Ceiling (HeaderBound physical physicalAt plugCost align plugged)
open AnswerCode.Route.Service (rootWidth)
open AnswerCode.Route.Compiler.Layout (localInputs)


def serviceGate :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    Slot.compiled (z.serviceSlot k P) localInputs (w.admission.subst ρ) (w.siteAtFrame k Q) := by
  let w := z.catalogFields k P
  let Q := (fullPorts k P).guarded
  let s := z.serviceSlot k P
  have ok := AnswerCode.Route.Service.liftProof w.admissionOk
  simp only [symbolOk,Formula.subst,Term.subst_binary,Term.subst_one] at ok
  have wide : 3 < s.arity := ((w.bind k Q).room k (frameWidth k)).wide
  let f : Program s.arity := .proj ⟨0,Nat.lt_trans (by decide) wide⟩
  change Slot.compiled s localInputs (w.admission.subst ρ) (Slot.unaryMark f)
  unfold Slot.compiled
  rw [Slot.markCode]
  change Proof localInputs (.eq (w.admission.subst ρ) (RootCode.gate (w.admission.subst ρ)))
  exact (RootCode.yes _ _ ok).symmEq

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields