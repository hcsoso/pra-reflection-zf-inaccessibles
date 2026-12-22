import TimeTravelZF.CertificateSessionMinimumSeedEdge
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


open Pattern (extend)
open ClaimCode.Path.ArithmeticRead (directValid)

theorem firstSlots :
    (fun d i => extend (z.startSlots k) d (Family.skipOld i)) = z.currentSlots k := by
  funext d i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

def startAgreement :
    let u := z.savedFields k P
    Proof hypotheses (.eq (u.initial k (u.predecessor k))
      (((z.screenData k P ok).extension k).code (z.startSlots k))) := by
  let A := z.screenData k P ok
  have r : Proof hypotheses (.eq ((z.savedFields k P).property k)
      (((A.propertyAt k).select Family.skipOld).code (extend (z.startSlots k)))) := by
    change Proof hypotheses (.eq _ ((A.propertyAt k).code
      (fun d i => extend (z.startSlots k) d (Family.skipOld i))))
    rw [z.firstSlots k]
    exact z.propertyAgreement k P ok room
  exact mapTwo .nodeCode (.refl _) (pairMove 2 (z.firstEdgeMatch k)
    (pairMove 2 (z.firstLegalMatch k) r))

def initialDenial :
    let u := z.savedFields k P
    Template.Row hypotheses width ((u.launching k).tail 0)
      (Assembly.neg (((z.screenData k P ok).extension k).atArgs (z.startSlots k 0))) := by
  let A := (z.screenData k P ok).extension k
  let v := z.startValid k
  have align := A.align v.stable (directValid (v.valid 0)).stable (fun _ => .refl _)
  exact ((z.savedFields k P).noLaunch k).cast
    (pairMove 3 ((z.startAgreement k P ok room).eqTrans align) (.refl _))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
