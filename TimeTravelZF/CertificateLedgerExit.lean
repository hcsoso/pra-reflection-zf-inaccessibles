import TimeTravelZF.CertificateLedgerDirectFinish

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

set_option maxHeartbeats 850000

open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
set_option maxHeartbeats 250000
set_option pp.maxSteps 310

def exitCreditMatch (log : Term 30) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let S := w.frame k Q
    let σ := w.liftedSlots k
    Proof hypotheses (.eq (S.form σ (solvent (w.ordinaryAtFrame k Q) log))
      (S.form σ (solvent (Mode.Screen.ordinary k (w.rawAt k Q)) log))) := by
  intro w Q S σ
  let i := z.catalogInspection k P (.var 0) (Pattern.extend σ)
  simp only [solvent,Inaccessible.Induction.Stored.valid,atBalance]
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _)
    (pairMove 3 (pairMove 3 i (.refl _)) (.refl _)))

def exitCash : Supply (z.exitLayout k P rest fallback cmd orig) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let Q := R.guarded
  let log := w.exitLog k R rest fallback cmd orig
  let ok := w.guardedFrame k R
  let v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  let h := (w.frame k Q).formulaOk ok v.up (solvent (Mode.Screen.ordinary k (w.rawAt k Q)) log)
  exact ⟨_,h,(z.logSolvent k P rest fallback cmd orig).cast (z.exitCreditMatch k P log)⟩

def exitScreened : Supply (z.exitLayout k P rest fallback cmd orig) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let Q := R.guarded
  let log := w.exitLog k R rest fallback cmd orig
  let ok := w.guardedFrame k R
  let v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  let h := (w.frame k Q).formulaOk ok v.up (oldSites (w.screenAt k Q) log)
  let C := w.certificateFormula k R rest fallback cmd orig
  let src : Procedure (w.frame k Q) [C] C := .logical (.premise .zero)
  let sites := src.conjLeft.conjLeft.conjLeft.conjRight.conjRight.conjLeft.conjRight.conjRight
  let G := w.numberScope k R rest fallback cmd orig
  let row := (Procedure.impIntro sites).run ok v.up G
  let cert := z.certificateSupply k P rest fallback cmd orig
  exact ⟨_,h,HistoryRow.apply (row.history (language k)) cert.row⟩


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields