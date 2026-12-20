import TimeTravelZF.CertificateArchiveReturn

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

def dispatchProof : Proof [] (dispatchLaw k) := by
  let Γ := [receiverOK k,checks k,moving k]
  have transit : Proof Γ (moving k) := .logical (.premise (.succ (.succ .zero)))
  have arg : Proof Γ (checks k) := .logical (.premise (.succ .zero))
  have safe : Proof Γ (receiverOK k) := .logical (.premise .zero)
  have call := Proof.conjLeft (Proof.conjLeft transit)
  have h := Proof.conjLeft call
  have details := Proof.conjRight h
  have fact := Proof.conjRight details
  have page := Proof.conjRight (Proof.conjRight fact)
  have recov : Proof Γ (data k (.var 21) (.var 0) (.var 1) (size (.var 10))
      (Cert.pointer baseState.receiverTree)) :=
    .conjIntro (.conjLeft details) (.conjIntro (.conjLeft fact) (.conjIntro (.conjLeft page)
      (.conjIntro (.conjRight page) (.conjRight call))))
  exact .impIntro (.impIntro (.impIntro
    (seedInsert (seedInsert (seedEmpty _ _ _ _ _ _ _ _ _) (.conjRight arg))
      (denialOk (leaf (.conjLeft h) recov) safe))))

theorem dispatchBound : Slot.formulaPeak (dispatchLaw k) + 1 ≤ frameWidth k :=
  (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))

def dispatchCompiled : z.conclusionAt k P.guarded
    (.imp (receiverOK k) (dispatchFormula k)) := by
  let w := z.withJournal k P.guarded
  let S := z.frame k P.guarded
  let L := Inaccessible.Induction.language k
  let G := (w.retained k).opened k
  have a := Template.Standard.applyFixed (Template.Root.fields k width z.symbol) G (dispatchProof k)
  have b := Row.cast a (S.staticForm _ (dispatchLaw k)
    (Nat.le_trans (dispatchBound k) (z.frameSize k P.guarded)))
  have c := HistoryRow.apply (Row.history b L) (Row.history (w.frameMoving k P.guarded) L)
  exact HistoryRow.apply c (Row.history (w.frameChecks k P.guarded) L)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
