import TimeTravelZF.CertificateSessionHistoryStartMatrixGate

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
variable {u : Term n}

namespace MatrixTrace
variable (book : Inaccessible.Induction.Transfer.Book)
open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)
open NumberGate (off truthAt testOf quotedHit arithmeticTest arithmeticHit nonzeroHit truthAtSub Part)
open NumberGate.LiteralPass.MatrixRead renaming lookup → volumeLookup
variable {m k : Nat} {p : Program 2}
open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen.Registers (Listed)
open Blocked.Complete (stock stage10)
open NumberGate (testedPart arithPart menu silentAt quiet splitMenu)
open NumberGate.LiteralPass (remainingThree exclude)
open Dynamic.Session.Prune (others)
open NumberGate.LiteralPass (actualPaths tablePaths actualHandler root key tableKey residual toTower factor)
open Inaccessible.Theory.Compile.TowerReplay renaming rules → towerRules
variable {A : Signed.Formula}

def actualCoverage (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m)
    (cat : M.catalogue = Volume.bodies (Matrix.book A ok)) :
    Coverage (Matrix.book A ok) (key M k init rest scanner A ok) :=
  stockPaths (Matrix.book A ok) (rest := rest) (NumberGate.LiteralPass.root M k init rest scanner A ok) cat
    (tablePaths M k init (Numeric.LeastLeaf.chain k rest) scanner
      (Volume.sites (Matrix.book A ok)) A m).succ

structure FullBounds (A : Signed.Formula) (ok : A.arity ≤ m) (s : Slot 2) : Prop where
  matrix : Bounds (Matrix.book A ok) s
  table : NumberGate.LiteralPass.Bounds s A ok

def fullCapacity (A : Signed.Formula) (ok : A.arity ≤ m) :
    Capacity (FullBounds A ok) := by derive_capacity

def toLegacy (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (ok : A.arity ≤ m) (cat : M.catalogue = Volume.bodies (Matrix.book A ok))
    (fit : FullBounds A ok slot)
    (src : Procedure slot Δ (Bridge.source (Volume.controller k A ok) u))
    (sets : Procedure slot Δ (noSets u)) (checked : Procedure slot Δ (truthAt u))
    (three : Procedure slot Δ (remainingThree (Volume.controller k A ok) u))
    (miss : Procedure slot Δ (off (tableKey M k init rest A ok) u)) :
    Procedure slot Δ (TreeScan.provesAt (towerRules k.pred) (Read.subject u) (Read.context u)) := by
  let q := Volume.controller k A ok
  rw [factor] at miss
  have upper := discharge (Matrix.book A ok) fit.matrix (residual k A ok)
    (actualCoverage M k init rest q A ok cat) src sets checked three miss
  exact toTower k ok fit.table (actualHandler M k init rest q A ok cat)
    (actualPaths M k init rest q A ok) src sets checked miss three upper

end MatrixTrace
end FixedLookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
