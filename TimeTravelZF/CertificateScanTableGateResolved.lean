import TimeTravelZF.CertificateScanTableGateAbsent
import TimeTravelZF.BoundaryTIProvenanceFrozenCombined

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

open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Grid Lowering

namespace NumberGate
variable {p t : Program 2} {a : Key}


open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Dynamic.Session.Prune (others)
variable {sites : List (Aux.F × Aux.Num)} {M : Model} {init : Program 1} {send : Program 3}


variable {book : Inaccessible.Induction.Transfer.Book}
variable {rest scanner : Program 3}
open Frozen.Registers (Listed)
open Blocked

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TreeScan.Travel.Agreement.ProofTree.Depth
open Numeric.ArithmeticLeaf (Action indexKey decodeKey decode_key)

structure Handler (p : Program 2) where
  basic : covered p
  arithmetic : arithCovered p

def actual (root : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)
    (cat : M.catalogue = Volume.bodies book) : Handler (Complete.stock root).entry.key :=
  ⟨installed root cat, stockCovered root⟩

def sitesWidth := max (neededWidth lastSites) (arithmeticWidth (arithmeticOnly lastSites))

def allAbsent (gt : 3 < slot.arity) (paths : Handler p)
    (cap : sitesWidth < slot.arity) (checked : Procedure slot Δ (truthAt u))
    (miss : Procedure slot Δ (off p u)) :
    Procedure slot Δ (absent u lastSites) :=
  restoreOrdinary gt paths.basic lastSites (fun _ h => h)
    (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) cap) miss
    (arithmeticAbsent gt paths.arithmetic _ (fun _ h => h)
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) cap) checked miss)

def resolved (r b : Program 3) (p : Program 2) (rows : List Key) (u : Term n) :=
  Formula.imp (off (NumberGate.menu (full r b) p rows) u)
    (.conj (off p u) (.imp (others (full r b) u) (.imp (outerMiss r b u) (result r u))))

def removeSites (gt : 3 < slot.arity) (paths : Handler p) (cap : sitesWidth < slot.arity)
    (r b : Program 3) (rows : List Key) (u : Term n) :
    Procedure slot Δ (.imp (replyLaw r b p rows u) (.imp (truthAt u) (resolved r b p rows u))) := by
  refine .impIntro (.impIntro (.impIntro (join gt ?_ ?_)))
  · exact .conjLeft (.impElim (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))
  · refine .impIntro (.impIntro ?_)
    have h : Procedure slot
        (outerMiss r b u :: others (full r b) u :: off (NumberGate.menu (full r b) p rows) u ::
          truthAt u :: replyLaw r b p rows u :: Δ)
        (.conj (off p u) (.imp (others (full r b) u) (.imp (outerMiss r b u)
          (.imp (absent u lastSites) (result r u))))) :=
      .impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
        (.logical (.premise (.succ (.succ .zero))))
    exact .impElim (.impElim (.impElim h.conjRight (.logical (.premise (.succ .zero))))
      (.logical (.premise .zero)))
      (allAbsent gt paths cap (.logical (.premise (.succ (.succ (.succ .zero))))) h.conjLeft)

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
