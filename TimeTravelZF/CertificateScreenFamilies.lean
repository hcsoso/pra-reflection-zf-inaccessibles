import TimeTravelZF.CertificateFamilyController

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program Stopping PRLogic PRA Scan Assembly Parameter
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
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)


open Mode.Screen
open Slot.compiled (less)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

open Slot.compiled (siteInput siteIndex)
open Slot (termPeak)


open Template.Bundle (Family)
open Template (pairMove)
open Inaccessible.Induction
open FamilyCode (inspectAtomOk inner)

def priorClosed (u : Term 2) : Proof hypotheses (well (.unary .succ u) (z.priorTest k)) := by
  let c := Pattern.expr (n := 2) (m := 0) Fin.elim0 .zero
  let σ : Pattern.Slots 2 29 := fun _ _ => c
  have ok : Pattern.Valid hypotheses u σ :=
    fun d _ => Pattern.exprProof (m := 0) Fin.elim0 (fun i => Fin.elim0 i) .zero
  have h := negOk (inspectAtomOk ok (RootCode.gateOk z.test))
  exact h

def answerClosed (u : Term 2) :
    Proof hypotheses (well (.unary .succ u)
      (.unary (AnswerCode.answers ClaimCode.generator) (.var 1))) :=
  AnswerCode.answerSafe ClaimCode.safe _ _

variable (ok : (z.frame k P).Good hypotheses)

def cashFamily := Family.marked ok (solvent (z.ordinaryAtFrame k P) (.var (n := 29) 10))
def journalFamily := (Family.marked ok (z.sourceFormula k P)).pair
  (Family.marked ok (oldSites (z.screenAt k P) (.var 10)))

def screenData := Family.controllerData (z.priorClosed k) answerClosed k
  (z.cashFamily k P ok) (z.journalFamily k P ok)

def cashAgreement :
    Proof hypotheses (.eq (z.credit k) ((z.cashFamily k P ok).code (Layout.slotsFor k z.input))) :=
  z.creditAgreement k P (frameWidth k) (frameCredit k) (Layout.slotsFor k z.input)

include ok in
def screenedSiteAgreement (room : ScreenRoom k (z.frame k P)) :
    Proof hypotheses (.eq (z.siteCode k (z.screenCode k P))
      ((z.frame k P).form (Layout.slotsFor k z.input)
        (oldSites (z.screenAt k P) (.var 10)))) := by
  have h : requiredWidth ≤ frameWidth k := Nat.le_trans (fitsController k) (frameController k)
  have r : Slot.compiled (z.frame k P) hypotheses (RootCode.gate (z.screenCode k P))
      (z.screenAt k P) :=
    (RootCode.yes _ _ (z.screenValid k P room ok)).eqTrans (z.screenAgreement k P room)
  have R := z.roomForSites k (frameWidth k) P h
  have le := z.frameSize k P
  unfold requiredWidth at h
  exact Slot.compiled.sites R (Layout.slotsFor k z.input) r (.var 10)
    (by change _ < (z.frame k P).arity; omega) (by change _ < (z.frame k P).arity; omega)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields