import TimeTravelZF.CertificateScreenDenialMatch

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

open Template.Bundle (shifted shifting shiftOk)
open ClaimCode.Path.ArithmeticRead (directValid)
variable (ok : (z.frame k P).Good hypotheses) (room : ScreenRoom k (z.frame k P))

def afterOpening := shifted (z.currentSlots k 0)

def afterOpeningOk :
    ∀ i, Proof hypotheses (expression (inner width) (z.afterOpening k i)) :=
  shiftOk ((Template.Root.arguments (Δ₂ := hypotheses) k width z.symbol).up.valid 0)

def noExtension :
    (z.savedFields k P).Fact k
      (Assembly.neg (((z.screenData k P ok).extension k).atArgs (z.afterOpening k))) := by
  let A := ((z.screenData k P ok).extension k).imply (Family.plain .falsum)
  let v := (Template.Root.arguments (Δ₂ := hypotheses) k width z.symbol).up
  let h := mapTwo Shift.form (z.denialAgreement k P ok room) (Proof.refl .zero)
  have e := A.move (shifting v.stable (directValid (z.afterOpeningOk k)).stable (fun _ => .refl _))
  exact ((z.savedFields k P).denial k).cast (h.eqTrans e)

def refuseExtension
    (h : HistoryRow (language k) hypotheses (inner width) (((z.savedFields k P).opened k).tail 0)
      (((z.screenData k P ok).extension k).atArgs (z.afterOpening k))) :
    (z.savedFields k P).OpenCase k :=
  ((z.noExtension k P ok room).history (language k)).apply h

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields