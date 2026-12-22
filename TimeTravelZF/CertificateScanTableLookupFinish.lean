import TimeTravelZF.CertificateScanTableLookupDown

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
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n} {k : Nat}

open FixedBook (full middle)
open Dynamic.Session.Prune (others)

def innerOthers (room : Room slot) (r b : Program 3)
    (more : Procedure slot Δ (others (full r b) u)) :
    Procedure slot Δ (others (Reader.scanner r) u) := by
  have space := room.book.room.scan
  have gt := space.wide
  have ns := Lift.pull space (ignore (successor _ _ _ _ _)) room.successorOk FixedBook.listRule b more.conjLeft
  have ni := Lift.pull space (inst _ _ _ _ _) room.instRuleOk FixedBook.listRule b more.conjRight.conjLeft
  have np := Lift.pull space (ignore (split _ _ _ _ _)) room.splitRuleOk FixedBook.listRule b more.conjRight.conjRight.conjLeft
  have nc := Lift.pull space (ignore (clash _ _ _ _ _)) room.clashRuleOk FixedBook.listRule b more.conjRight.conjRight.conjRight
  exact join gt ns (join gt ni (join gt np nc))

def outerMiss (r b : Program 3) (u : Term n) :=
  (TreeScan.enabled b (full r b) (Slot.registerNode u) (Slot.registerContext u)).neg

def result (r : Program 3) (u : Term n) :=
  TreeScan.enabled r (Reader.scanner r) (Slot.registerNode u) (Slot.registerContext u)

def unresolved (r b : Program 3) (u : Term n) :=
  Formula.imp (others (full r b) u) (.imp (outerMiss r b u)
    (.imp (absent u (leaves Index.entries)) (result r u)))

def finish (room : Room slot) (r b : Program 3)
    (src : Procedure slot Δ (Bridge.source (full r b) u))
    (more : Procedure slot Δ (others (full r b) u))
    (outerOff : Procedure slot Δ (outerMiss r b u))
    (gone : Procedure slot Δ (absent u (leaves Index.entries))) :
    Procedure slot Δ (result r u) := by
  let x := Slot.registerNode u
  let s := middle r
  have off := down room r b src.conjLeft more
  have no := ((instantiate (Δ := Δ) Index.entries (fun _ h => h) room.casesOk u
    (.unary (TreeScan.scan s) (TreeScan.lhs x)) (.unary (TreeScan.scan s) (TreeScan.rhs x))).impElim off).impElim gone
  exact FixedBook.reduce room.book r b u src.conjLeft
    (join room.book.room.scan.wide outerOff no) (innerOthers room r b more) src.conjRight

def discharge (room : Room slot) (r b : Program 3) (u : Term n) :
    Procedure slot Δ (.imp (Bridge.source (full r b) u) (unresolved r b u)) :=
  .impIntro (.impIntro (.impIntro (.impIntro (finish room r b
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))))

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
