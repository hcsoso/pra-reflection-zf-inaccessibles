import TimeTravelZF.CertificateScanTableLiteralReduce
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

def tableKey (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) :=
  (Complete.menu (book := Matrix.book A ok) (rest := rest)
    (Frozen.Registers.literalTable M k init rest A ok)).key

theorem factor (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) :
    tableKey M k init rest A ok =
      NumberGate.menu (Volume.controller k A ok)
        (key M k init rest (Volume.controller k A ok) A ok)
        (Volume.numbers (Matrix.book A ok) k) :=
  keyEq (stock (book := Matrix.book A ok) (rest := rest)
    (Frozen.Registers.literalTable M k init rest A ok)).entry (Volume.numbers (Matrix.book A ok) k)

def route (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) (u : Term n) :=
  let q := Volume.controller k A ok
  Formula.imp (Bridge.source q u) (.imp (noSets u) (.imp (truthAt u)
    (.imp (off (tableKey M k init rest A ok) u) (.imp (remainingThree q u)
      (.imp (outerMiss (residual k A ok) (MatrixRead.lookup (Matrix.book A ok)) u)
        (TreeScan.provesAt (towerRules k.pred) (Read.subject u) (Read.context u)))))))

def routeProof (M : Model) (k : Nat) (init : Program 1) (rest : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) (cat : M.catalogue = Volume.bodies (Matrix.book A ok))
    (bounds : Bounds slot A ok) (u : Term n) : Procedure slot Δ (route M k init rest A ok u) := by
  unfold route
  rw [factor]
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  let q := Volume.controller k A ok
  exact toTower k ok bounds (actualHandler M k init rest q A ok cat) (actualPaths M k init rest q A ok)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end LiteralPass
end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
