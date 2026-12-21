import TimeTravelZF.CertificateScreenSkip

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

def propertyAgreement :
    Proof hypotheses (.eq ((z.savedFields k P).property k)
      (((z.screenData k P ok).propertyAt k).code (z.currentSlots k))) :=
  mapTwo .nodeCode (.refl _) (z.contentsAgreement k P ok room)

def denialAgreement :
    Proof hypotheses (.eq ((z.savedFields k P).denied k)
      (Assembly.neg (((z.screenData k P ok).extension k).code (z.currentSlots k)))) := by
  have member := (mapTwo Shift.form (z.propertyAgreement k P ok room) (Proof.refl .one)).eqTrans
    (z.skipProperty k (z.screenData k P ok))
  have body := pairMove 2 (z.edgeMatch k) (pairMove 2 (z.legalMatch k) member)
  exact pairMove 3 (mapTwo .nodeCode (.refl _) body) (.refl _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields