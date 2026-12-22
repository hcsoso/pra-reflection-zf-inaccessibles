import TimeTravelZF.CertificateScanTableLookupSets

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

open TreeScan.Separate
open SetBirth.Loaded.Permit (SetKeys.insertRule)
open Dynamic.Session.UnaryRead (changeLeaf)

open Dynamic
open FixedBook (full)
open Dynamic.Session.Prune (others)

def directSets {D : Session} (room : Session.SessionRoom D.k slot)
    (off : Procedure slot Δ (D.unavailable u)) : Procedure slot Δ (noSets u) := by
  refine .impElim (.impIntro (join room.sets.wide ?_ ?_)) off.conjRight
  · exact .impIntro (.impElim (.conjLeft (.logical (.premise (.succ .zero))))
      (changeLeaf 18 Leaf.insertKeys D.scanner room.sets.insert (.logical (.premise .zero))))
  · exact .impIntro (.impElim (.conjRight (.logical (.premise (.succ .zero))))
      (changeLeaf 19 [Lowering.fixed 8 TriggerKeys.collectKey] D.scanner room.sets.collect
        (.logical (.premise .zero))))

def fixedSites := leaves Index.entries
def finalSites := rest fixedSites

theorem fixedSubset : fixedSites ⊆ Index.entries := by
  intro e mem
  exact (List.mem_filter.mp mem).1

def obligation (r b : Program 3) (u : Term n) :=
  Formula.imp (others (full r b) u) (.imp (outerMiss r b u)
    (.imp (absent u finalSites) (result r u)))

def passSets (bound : Slot.formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < slot.arity)
    (r b : Program 3) (u : Term n) :
    Procedure slot Δ (.imp (unresolved r b u) (.imp (noSets u) (obligation r b u))) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  have step := restoreAt (Δ := absent u finalSites :: outerMiss r b u :: others (full r b) u ::
    noSets u :: unresolved r b u :: Δ) fixedSites fixedSubset bound u
  refine .impElim (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ .zero))))) (.logical (.premise (.succ .zero)))) ?_
  exact .impElim (.impElim step (.logical (.premise (.succ (.succ (.succ .zero))))))
    (.logical (.premise .zero))

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
