import TimeTravelZF.CertificateScreenMaximal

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

open Template.Bundle (front)
variable (ok : (z.frame k P).Good hypotheses) (room : ScreenRoom k (z.frame k P))

def savedRow (a : Term 2) :=
  HistoryRow (language k) hypotheses (inner width) (((z.savedFields k P).opened k).tail 0) a

def nextVector (t x : Term 2) (i : Fin 29) :=
  Pattern.expr (Template.Bundle.front x (fun j => Template.Bundle.front t (z.afterOpening k) (Family.skipOld j))) (Layout.pattern k i)

/-- Both existential introductions use the same destination tape. The
archive, payment and journal are all checked at one payload expression. -/
def excludeDestination {t x : Term 2}
    (ht : Proof hypotheses (expression (inner width) t))
    (hx : Proof hypotheses (expression (inner width) x))
    (edge : z.savedRow k P ((Family.plain (Δ := hypotheses) (Family.transition k)).atArgs
      (Template.Bundle.front t (z.afterOpening k))))
    (legal : z.savedRow k P ((Family.plain (Δ := hypotheses) (Family.legalNext k)).atArgs
      (Template.Bundle.front t (z.afterOpening k))))
    (data : z.savedRow k P ((z.screenData k P ok).atArgs (z.nextVector k t x))) :
    (z.savedFields k P).OpenCase k :=
  z.refuseExtension k P ok room ((z.screenData k P ok).showExtension
    (((z.savedFields k P).opened k).valid 0) (z.afterOpeningOk k) ht hx edge legal data)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields