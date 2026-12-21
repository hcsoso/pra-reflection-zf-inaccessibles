import TimeTravelZF.CertificateScreenDispatch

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
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)

open TreeScan.Travel (mem)
open Inaccessible.Induction
open PRA.Specialize

def screenLocation : z.screenConclusion k P.guarded located := by
  let w := z.withJournal k P.guarded
  let G := (w.screenedJournal k P.guarded).opened k
  let L := Inaccessible.Induction.language k
  have p := Template.Standard.applyFixed (Template.Root.fields k width z.symbol) G (locate k)
  have h := HistoryRow.apply (Template.Row.history p L)
    (Template.Row.history ((w.screenedJournal k P.guarded).movingProof k) L)
  exact HistoryRow.cast h ((z.frame k P.guarded).staticForm _ located (z.locateBound k P.guarded))


def screenSolvent :
    let w := (z.withJournal k P).screenedJournal k P
    w.Fact k ((z.frame k P).form (Layout.slotsFor k z.input)
      (solvent (z.ordinaryAtFrame k P) (.var 10))) := by
  let w := (z.withJournal k P).screenedJournal k P
  exact (w.creditProof k).cast (z.creditAgreement k P (frameWidth k) (frameCredit k)
    (Layout.slotsFor k z.input))

def screenPayment : z.screenConclusion k P.guarded (z.payment k P.guarded) := by
  let Q := P.guarded
  let u := (z.withJournal k Q).screenedJournal k Q
  let L := Inaccessible.Induction.language k
  have law : Procedure (z.frame k Q) [] (.imp (solvent (z.ordinaryAtFrame k Q) (.var 10))
      (.imp located (z.payment k Q))) := by
    refine .impIntro (.impIntro ?_)
    unfold payment
    rw [← atBalance]
    exact lookupStored (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  have r := law.run (z.guardedFrame k P) (Template.Root.fields k width z.symbol) (u.opened k)
  exact HistoryRow.apply (HistoryRow.apply (Template.Row.history r L)
    (Template.Row.history (z.screenSolvent k Q) L)) (z.screenLocation k P)

def screenCredit (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    (z.catalogFields k P).screenConclusion k (fullPorts k P).guarded receiverCredit :=
  HistoryRow.apply ((z.catalogFields k P).screenPayment k (fullPorts k P))
    (z.screenAbsent k P rest fallback cmd orig proofs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields