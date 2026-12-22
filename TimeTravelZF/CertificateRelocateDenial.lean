import TimeTravelZF.CertificateRelocateCredit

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

def realCredit (ok : (z.frame k P).Good hypotheses) :=
  Family.marked ok (Provenance.solvent (Mode.Screen.ordinary k (z.rawAt k P)) (.var (n := 29) 10))

def realData (ok : (z.frame k P).Good hypotheses) :=
  Family.controllerData (z.priorClosed k) answerClosed k
    (z.realCredit k P ok) (z.journalFamily k P ok)

def creditMatch (σ : Pattern.Slots 2 29) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let ok := w.guardedFrame k (fullPorts k P)
    Proof hypotheses (.eq ((w.cashFamily k Q ok).code σ) ((w.realCredit k Q ok).code σ)) := by
  intro w Q ok
  let S := w.frame k Q
  let i := z.catalogInspection k P (.var 0) (Pattern.extend σ)
  change Proof hypotheses (.eq (S.form σ (Provenance.solvent (w.ordinaryAtFrame k Q) (.var 10)))
    (S.form σ (Provenance.solvent (Mode.Screen.ordinary k (w.rawAt k Q)) (.var 10))))
  simp only [Provenance.solvent,Inaccessible.Induction.Stored.valid,Provenance.atBalance]
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _)
    (pairMove 3 (pairMove 3 i (.refl _)) (.refl _)))

def realDenial :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let ok := w.guardedFrame k (fullPorts k P)
    (w.savedFields k Q).Fact k
      (((w.realData k Q ok).extension k).deny.atArgs (w.afterOpening k)) := by
  intro w Q ok
  let r := w.noExtension k Q ok (w.screenRoom k (receiverPorts k P))
  let e := Family.changeCredit (hp := w.priorClosed k) (ha := answerClosed) k
    (w.cashFamily k Q ok) (w.realCredit k Q ok) (w.journalFamily k Q ok)
    (z.creditMatch k P) (ClaimCode.Path.ArithmeticRead.direct (w.afterOpening k))
  exact r.cast e

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields