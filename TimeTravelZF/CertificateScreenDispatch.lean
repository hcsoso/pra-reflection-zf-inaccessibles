import TimeTravelZF.CertificateScreenInspection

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

open TreeScan TreeScan.Travel TreeScan.Travel.Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (rebuilt twin denialOk)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming empty → seedEmpty, insert → seedInsert
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested (data leaf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Refill renaming allowed → receiverAllowed
open Template (HistoryRow Row)

def screenDispatch : z.screenConclusion k P.guarded
    (.imp (receiverOK k) (dispatchFormula k)) := by
  let w := z.withJournal k P.guarded
  let S := z.frame k P.guarded
  let L := Inaccessible.Induction.language k
  let G := (w.screenedJournal k P.guarded).opened k
  have a := Template.Standard.applyFixed (Template.Root.fields k width z.symbol) G (dispatchProof k)
  have b := Row.cast a (S.staticForm _ (dispatchLaw k)
    (Nat.le_trans (dispatchBound k) (z.frameSize k P.guarded)))
  have c := HistoryRow.apply (Row.history b L) (Row.history (w.screenMoving k P.guarded) L)
  exact HistoryRow.apply c (Row.history (w.screenChecks k P.guarded) L)


def screenPermission :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    w.screenConclusion k Q (.imp (prior (w.ordinaryAtFrame k Q) receiverAddress) (receiverOK k)) := by
  let w := z.catalogFields k P
  let Q := (fullPorts k P).guarded
  let u := w.withJournal k Q
  let L := Inaccessible.Induction.language k
  let G := (u.screenedJournal k Q).opened k
  have r := (w.catalogRule k P (w.rawAt k Q)).run (w.guardedFrame k (fullPorts k P))
    (Template.Root.fields k width w.symbol) G
  have a := HistoryRow.apply (Row.history r L) (Row.history (u.screenMoving k Q) L)
  have b := HistoryRow.apply a (Row.history (u.screenChecks k Q) L)
  have c := HistoryRow.apply b (Row.history (u.screenPages k Q) L)
  have e := z.catalogInspection k P receiverAddress (Layout.slotsFor k w.input)
  exact HistoryRow.cast c (Template.pairMove 3 e.symmEq (.refl _))

def screenAbsent (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    w.screenConclusion k Q (w.absent k Q) := by
  let w := z.catalogFields k P
  let Q := (fullPorts k P).guarded
  let u := w.withJournal k Q
  let G := (u.screenedJournal k Q).opened k
  let L := Inaccessible.Induction.language k
  let A := prior (w.ordinaryAtFrame k Q) receiverAddress
  let B := receiverOK k
  let C := dispatchAt k (w.cost k Q)
  have law : Procedure (w.frame k Q) [] (.imp (.imp A B) (.imp (.imp B C) (.imp C.neg A.neg))) :=
    .impIntro (.impIntro (.impIntro (.impIntro
      (.impElim (.logical (.premise (.succ .zero)))
        (.impElim (.logical (.premise (.succ (.succ .zero))))
          (.impElim (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise .zero))))))))
  have cut := law.run (w.guardedFrame k (fullPorts k P)) (Template.Root.fields k width w.symbol) G
  have r := w.screenHeader k Q (w.screenDispatch k (fullPorts k P))
  unfold inputHeader at r
  rw [Formula.subst,receiverSub,dispatchSub] at r
  have no := w.rejectDispatch k (receiverPorts k P) rest fallback cmd orig proofs
  exact HistoryRow.apply (HistoryRow.apply (HistoryRow.apply (Row.history cut L)
    (z.screenPermission k P)) r) no

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields