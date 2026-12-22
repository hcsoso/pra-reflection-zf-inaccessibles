import TimeTravelZF.CertificateScanTableShortBook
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

open Dynamic.Session.ShortBook (keepSchema)
open Inaccessible.Theory.Compile.TowerReplay renaming rules → towerRules
open FixedBook (middle listRule)

def dropKeep (space : Space slot) (bound : Slot.formulaPeak (keepSchema Term.var) < slot.arity)
    (r b : Program 3) (miss : Procedure slot Δ (Read.accepts (full r b) u).neg) :
    Procedure slot Δ (ruleAt (TreeScan.Keep.rule 1) (Reader.scanner r) u).neg := by
  have back := pullRead space (s := Reader.scanner r) (t := full r b)
    (fun x => Lift.transfer space _ listRule b x) (u := u) miss
  refine .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))) back
  exact Dynamic.Session.ShortBook.keep (q := Reader.scanner r) (x := Read.subject u) (g := Read.context u) space.wide bound (.logical (.premise .zero))

def returnToTower (gt : 3 < slot.arity) (k : Nat) (q : Program 3)
    (hit : Procedure slot Δ (ruleAt (Specialize.legacy k) q u)) :
    Procedure slot Δ (TreeScan.provesAt (towerRules k.pred) (Read.subject u) (Read.context u)) :=
  enterScan gt hit.conjLeft (.chainEq gt (.small gt
    (legacyRow (towerRules k.pred) q (Read.subject u)).symmEq) hit.conjRight)

def residual (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  Specialize.table (Specialize.extra k) A ok

def removeTable (room : Slot.ScanRoom slot) (k : Nat) (ok : A.arity ≤ m)
    (paths : Paths p A m)
    (short : Slot.formulaPeak (keepSchema Term.var) < slot.arity)
    (cap : Slot.formulaPeak (MatrixRead.law (Matrix.book A ok) Term.var) < slot.arity)
    (disabled : Procedure slot Δ (Read.accepts
      (full (residual k A ok) (MatrixRead.lookup (Matrix.book A ok))) u).neg)
    (miss : Procedure slot Δ (off p u))
    (hit : Procedure slot Δ (result (residual k A ok) u)) :
    Procedure slot Δ (TreeScan.provesAt (towerRules k.pred) (Read.subject u) (Read.context u)) := by
  let v := Matrix.book A ok
  let r := residual k A ok
  let inner := Reader.scanner r
  have gt := room.scan.wide
  have no := MatrixRead.reject v room cap (middle r) inner
    (x := Read.subject u) (g := Read.context u) disabled
  have right := peel (right := Specialize.menu A m (Specialize.extra k) m) gt no hit
  have extra := skip gt paths inner (Specialize.extra k) m (Nat.le_refl _) miss right
  have stopped := dropKeep room.scan short r (MatrixRead.lookup v) disabled
  exact returnToTower gt k inner (peel (right := Specialize.legacy k) gt stopped extra)

end LiteralPass
end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
