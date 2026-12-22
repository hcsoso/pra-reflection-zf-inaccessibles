import TimeTravelZF.CertificateScanTableLiteralRead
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

def root (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) :=
  table M k init (Numeric.LeastLeaf.chain k rest) scanner (Volume.sites (Matrix.book A ok)) A m

def key (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) :=
  (stock (book := Matrix.book A ok) (rest := rest) (root M k init rest scanner A ok)).entry.key

def actualPaths (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m) : Paths (key M k init rest scanner A ok) A m :=
  (tablePaths M k init (Numeric.LeastLeaf.chain k rest) scanner
    (Volume.sites (Matrix.book A ok)) A m).extend
    (viaRoot (book := Matrix.book A ok) (rest := rest) (root M k init rest scanner A ok))

def actualHandler (M : Model) (k : Nat) (init : Program 1) (rest scanner : Program 3)
    (A : Signed.Formula) (ok : A.arity ≤ m)
    (cat : M.catalogue = Volume.bodies (Matrix.book A ok)) :
    Handler (key M k init rest scanner A ok) :=
  actual (book := Matrix.book A ok) (rest := rest) (root M k init rest scanner A ok) cat

def noSuccessor (gt : 3 < slot.arity) (paths : Paths p A m) (q : Program 3)
    (miss : Procedure slot Δ (off p u)) :
    Procedure slot Δ (ruleAt (Literal.rule Literal.successorBody) q u).neg :=
  exclude gt paths.succ q miss

/-- The reply table uses increasing indices but the scanner tests the
largest remaining index first. Membership supplies the required path. -/
def skip (gt : 3 < slot.arity) (paths : Paths p A m) (q r : Program 3)
    (j : Nat) (le : j ≤ m) (miss : Procedure slot Δ (off p u))
    (hit : Procedure slot Δ (ruleAt (Specialize.menu A m r j) q u)) :
    Procedure slot Δ (ruleAt r q u) := by
  match j with
  | 0 => exact hit
  | j+1 =>
    have no := exclude gt (paths.param j le) q miss
    exact skip gt paths q r j (Nat.le_of_succ_le le) miss
      (peel (right := Specialize.menu A m r j) gt no hit)
termination_by structural j

end LiteralPass
end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
