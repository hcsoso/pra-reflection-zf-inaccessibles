import TimeTravelZF.CertificateScreenFamilies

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

variable (ok : (z.frame k P).Good hypotheses) (room : ScreenRoom k (z.frame k P))

def savedFields := (z.withJournal k P).screenedJournal k P

def savedAgreement :
    Proof hypotheses (.eq ((z.savedFields k P).journal)
      ((z.journalFamily k P ok).code (Layout.slotsFor k z.input))) := by
  let u := z.withJournal k P
  have outer := RootCode.yes (u.screenedJournal k P).log bottom (u.bothOk k (u.screenCode k P))
  have innerEq := RootCode.yes u.log bottom (z.journalValid k P ok)
  have sites := u.screenedSiteAgreement k P ok room
  exact outer.eqTrans (pairMove 2 innerEq sites)

def contentsAgreement :
    Proof hypotheses (.eq ((z.savedFields k P).contents k)
      ((z.screenData k P ok).code (Layout.slotsFor k z.input))) := by
  have frontEq := pairMove 2 (Proof.refl (z.localForm k (ready k)))
    (pairMove 2 (Proof.refl (z.localForm k (grade k)))
      (pairMove 2 (Proof.refl (z.archive k))
        (pairMove 2 (z.cashAgreement k P ok) (Proof.refl (z.localForm k (moving k))))))
  have backEq := pairMove 2 (pairMove 2 (Proof.refl (z.localForm k (physical k)))
    (pairMove 2 (z.savedAgreement k P ok room) (Proof.refl (z.localForm k (pages k)))))
    (Proof.refl (z.localForm k (checks k)))
  exact pairMove 2 frontEq backEq

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields