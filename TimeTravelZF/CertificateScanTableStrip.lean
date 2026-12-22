import TimeTravelZF.CertificateScanTableFixed

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Lowering TreeScan.Travel.Inputs.Archive
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming restriction → restrictionOf
namespace FixedBook
def bound := Slot.maximum (fun e => Slot.formulaPeak (law e Term.var))

def reject (room : Slot.ScanRoom slot) (wide : bound < slot.arity)
    (e : Index.Idx) (q b inner : Program 3)
    (off : Procedure slot Δ (restrictionOf (overlay (overlay q listRule) b) x g).neg) :
    Procedure slot Δ (TreeScan.enabled (ClosedUse.rule (Index.entry e).closed) inner x g).neg := by
  have gt := room.scan.wide
  have fits := Nat.lt_of_le_of_lt (Slot.below (fun i => Slot.formulaPeak (law i Term.var)) e) wide
  refine .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))) off
  apply Dynamic.Session.BookRead.singleton gt room.books.cell (f := item e) (l := child e)
  have parsed := (instantiate (Δ := TreeScan.enabled (ClosedUse.rule (Index.entry e).closed) inner x g ::
    (restrictionOf (overlay (overlay q listRule) b) x g).neg :: Δ)
    e fits x g (.unary (TreeScan.scan inner) (TreeScan.lhs x))
    (.unary (TreeScan.scan inner) (TreeScan.rhs x))).conjRight.impElim (.logical (.premise .zero))
  exact join gt parsed.conjLeft (join gt parsed.conjRight (checked e room.scan fits q b))

def strip (room : Slot.ScanRoom slot) (wide : bound < slot.arity)
    (q b inner rest : Program 3)
    (off : Procedure slot Δ (restrictionOf (overlay (overlay q listRule) b) x g).neg)
    {k : Nat} (indices : Fin k → Index.Idx)
    (hit : Procedure slot Δ (TreeScan.enabled
      (Inaccessible.Induction.Transfer.extend rest (List.ofFn fun i => Index.entry (indices i))) inner x g)) :
    Procedure slot Δ (TreeScan.enabled rest inner x g) := by
  induction k with
  | zero => simpa only [List.ofFn_zero,Inaccessible.Induction.Transfer.extend] using hit
  | succ k ih =>
    rw [List.ofFn_succ,Inaccessible.Induction.Transfer.extend] at hit
    exact ih (fun i => indices i.succ) (Dynamic.Session.Prune.peel room.scan.wide
      (reject room wide (indices 0) q b inner off) hit)

theorem enumeration :
    (List.ofFn fun i : Index.Idx => Index.entry i) = transferBooks := by
  change (List.ofFn fun i : Fin transferBooks.length => transferBooks[i.val]) = transferBooks
  exact List.ofFn_getElem

def removeBooks (room : Slot.ScanRoom slot) (wide : bound < slot.arity)
    (q b inner rest : Program 3)
    (off : Procedure slot Δ (restrictionOf (overlay (overlay q listRule) b) x g).neg)
    (hit : Procedure slot Δ (TreeScan.enabled
      (Inaccessible.Induction.Transfer.extend rest transferBooks) inner x g)) :
    Procedure slot Δ (TreeScan.enabled rest inner x g) := by
  apply strip room wide q b inner rest off (fun i : Index.Idx => i)
  rw [enumeration]
  exact hit

end FixedBook

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
