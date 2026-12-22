import TimeTravelZF.CertificateSessionMinimumMajorantRowsShiftSlot
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term


private def twice := square.after square

private theorem pairStep {j a b r s m : Nat} (hm : Coding.node j (Coding.pair a b) ≤ m)
    (hr : r ≤ twice.iter a m) (hs : s ≤ twice.iter b m) :
    Coding.node j (Coding.pair r s) ≤ twice.iter (Coding.node j (Coding.pair a b)) m := by
  have ha := Nat.le_trans hr (twice.iterLe (Coding.left_le_pair a b) m)
  have hb := Nat.le_trans hs (twice.iterLe (Coding.right_le_pair a b) m)
  have bound := Arithmetic.Certificate.Majorant.below ha hb
  change Coding.node j (Coding.pair r s) ≤ square.run (square.run (twice.iter (Coding.pair j (Coding.pair a b)) m))
  have lt := Coding.right_le_pair j (Coding.pair a b)
  apply Arithmetic.Certificate.Majorant.below
  · exact Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.left) (Nat.le_trans hm (Nat.le_trans (twice.iterGrow ..) (square.grow _)))
  · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans bound (square.mono (twice.iterLe lt _)))

private theorem shiftCode (d : Nat) (t : Aux.Num) {m : Nat} (ht : t.code ≤ m) :
    (Aux.subTerm (shiftAt d) t).code ≤ twice.iter t.code m := by
  induction t with
  | var i =>
    rw [Aux.subTerm,shiftedIndex]
    change Coding.node 0 (if i < d then i else i + 1) ≤
      square.run (square.run (twice.iter (Coding.pair 0 i) m))
    have h := Nat.le_trans ht (Nat.le_trans (twice.iterGrow (Coding.pair 0 i) m) (square.grow _))
    apply Arithmetic.Certificate.Majorant.below (Nat.zero_le _)
    have r : i < Coding.node 0 i := Arithmetic.Certificate.Majorant.right
    exact Nat.le_trans (by split; exact Nat.le_of_lt r; exact r) h
  | zero => exact Nat.le_trans ht (twice.iterGrow ..)
  | succ t ih =>
    have r : t.code < Coding.node 2 t.code := Arithmetic.Certificate.Majorant.right
    have h := ih (Nat.le_trans (Nat.le_of_lt r) ht)
    change Coding.node 2 (Aux.subTerm (shiftAt d) t).code ≤
      square.run (square.run (twice.iter (Coding.pair 2 t.code) m))
    apply Arithmetic.Certificate.Majorant.below
    · exact Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.left) (Nat.le_trans ht (Nat.le_trans (twice.iterGrow ..) (square.grow _)))
    · exact Nat.le_trans h (Nat.le_trans (twice.iterLe (Coding.right_le_pair ..) _) (square.grow _))
  | add a b ia ib =>
    apply pairStep (a := a.code) (b := b.code) (j := 3) ht
    · exact ia (Nat.le_trans (Coding.left_le_pair ..) (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right) ht))
    · exact ib (Nat.le_trans (Coding.right_le_pair ..) (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right) ht))
  | mul a b ia ib =>
    apply pairStep (a := a.code) (b := b.code) (j := 4) ht
    · exact ia (Nat.le_trans (Coding.left_le_pair ..) (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right) ht))
    · exact ib (Nat.le_trans (Coding.right_le_pair ..) (Nat.le_trans (Nat.le_of_lt Arithmetic.Certificate.Majorant.right) ht))

theorem shiftSize {d : Aux.F → Nat} {t : Aux.F → Aux.Num} (ht : NumLift.Size t) :
    NumLift.Size (fun A => Aux.subTerm (shiftAt (d A)) (t A)) :=
  (ht.apply (twice.repeatAt .same .same)).congr (fun A => shiftCode (d A) (t A) (Nat.le_refl _))

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
