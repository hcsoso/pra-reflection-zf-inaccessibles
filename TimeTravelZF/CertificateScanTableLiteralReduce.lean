import TimeTravelZF.CertificateScanTableLiteralTail
import TimeTravelZF.BoundaryTIProvenanceFrozenResolveAll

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

open Dynamic.Session.Prune (peel)
open Blocked.Complete (stock)
namespace LiteralPass
variable {m : Nat} {A : Signed.Formula}

open Inaccessible.Theory.Compile.TowerReplay renaming rules → towerRules
open Dynamic.Session.ShortBook (keepSchema)

def remainingThree (q : Program 3) (u : Term n) :=
  Formula.conj (ruleAt TreeScan.Inst.rule q u).neg
    (.conj (ruleAt TreeScan.splitRule q u).neg (ruleAt TreeScan.clashRule q u).neg)

structure Bounds (s : Slot 2) (A : Signed.Formula) (ok : A.arity ≤ m) : Prop where
  room : FixedLookup.Room s
  sets : Slot.formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < s.arity
  numbers : Slot.formulaPeak (numbersLaw finalSites (.var (n := 1) 0)) < s.arity
  sites : sitesWidth < s.arity
  short : Slot.formulaPeak (keepSchema Term.var) < s.arity
  matrix : Slot.formulaPeak (MatrixRead.law (Matrix.book A ok) Term.var) < s.arity

def capacity (A : Signed.Formula) (ok : A.arity ≤ m) :
    Capacity (fun s => Bounds s A ok) := by derive_capacity

def reduceToTable (room : FixedLookup.Room slot)
    (sets : Slot.formulaPeak (restoreLaw fixedSites (.var (n := 1) 0)) < slot.arity)
    (numbers : Slot.formulaPeak (numbersLaw finalSites (.var (n := 1) 0)) < slot.arity)
    (sites : sitesWidth < slot.arity)
    (r b : Program 3) (rows : List Key) (sub : keysOf finalSites ⊆ rows)
    (paths : Handler p) (lits : Paths p A m)
    (src : Procedure slot Δ (Bridge.source (full r b) u))
    (direct : Procedure slot Δ (noSets u))
    (truth : Procedure slot Δ (truthAt u))
    (miss : Procedure slot Δ (off (NumberGate.menu (full r b) p rows) u))
    (three : Procedure slot Δ (remainingThree (full r b) u))
    (outerOff : Procedure slot Δ (outerMiss r b u)) :
    Procedure slot Δ (.conj (off p u) (result r u)) := by
  have gt := room.book.room.scan.wide
  have first := ((passSets sets r b u).impElim ((discharge room r b u).impElim src)).impElim direct
  have second := (reduceNumbers room r b numbers u).impElim first
  have third := (fromReply gt r b p rows sub u).impElim second
  have active := (((removeSites gt paths sites r b rows u).impElim third).impElim truth).impElim miss
  have succOff := noSuccessor gt lits (full r b) active.conjLeft
  exact join gt active.conjLeft ((active.conjRight.impElim (join gt succOff three)).impElim outerOff)

def toTower (k : Nat) (ok : A.arity ≤ m) (bounds : Bounds slot A ok)
    (paths : Handler p) (lits : Paths p A m)
    (src : Procedure slot Δ (Bridge.source (Volume.controller k A ok) u))
    (direct : Procedure slot Δ (noSets u))
    (truth : Procedure slot Δ (truthAt u))
    (miss : Procedure slot Δ (off (NumberGate.menu (Volume.controller k A ok) p
      (Volume.numbers (Matrix.book A ok) k)) u))
    (three : Procedure slot Δ (remainingThree (Volume.controller k A ok) u))
    (outerOff : Procedure slot Δ (outerMiss (residual k A ok) (MatrixRead.lookup (Matrix.book A ok)) u)) :
    Procedure slot Δ (TreeScan.provesAt (towerRules k.pred) (Read.subject u) (Read.context u)) := by
  have pair := reduceToTable bounds.room bounds.sets bounds.numbers bounds.sites (residual k A ok)
    (MatrixRead.lookup (Matrix.book A ok)) _ (keysCovered (Matrix.book A ok) k finalSubset)
    paths lits src direct truth miss three outerOff
  exact removeTable bounds.room.book.room k ok lits bounds.short bounds.matrix
    src.conjLeft.conjLeft pair.conjLeft pair.conjRight

end LiteralPass
end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
