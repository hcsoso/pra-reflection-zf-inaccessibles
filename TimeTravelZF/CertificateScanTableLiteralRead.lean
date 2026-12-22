import TimeTravelZF.CertificateScanTableResolved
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

/-- Each literal reads the context stored at the current node. Neither
branch value is inspected. -/
def asRule (p : Program 2) := p.apply₂ TreeScan.current TreeScan.contextP

def readRule (p : Program 2) (x y z : Term n) :
    ArithmeticRow Δ (.eq (.ternary (asRule p) x y z) (.binary p x (TreeScan.ctx x))) := by
  have head : ArithmeticRow Δ (.eq (.app TreeScan.current (input x y z)) x) :=
    .project _ 0
  have first := ArithmeticRow.unaryApp TreeScan.contextOf head
  let σ : Fin 1 → Term n := Fin.cases x Fin.elim0
  have e : ArithmeticRow Δ (.eq (.unary TreeScan.contextOf x) (TreeScan.ctx x)) :=
    .unaryApp .rightCode (.unaryApp .rightCode
      (.unaryApp .leftCode (.refl (.app .pred σ))))
  exact .binaryApp p head (first.eqTrans e)

def inspect (gt : 3 < slot.arity) (p : Program 2) (q : Program 3)
    (h : Procedure slot Δ (TreeScan.enabled (asRule p) q (Read.subject u) (Read.context u))) :
    Procedure slot Δ (fires p u) := by
  have same := Procedure.binary gt p (.small gt (.refl (Read.subject u))) h.conjLeft
  have e := Procedure.chainEq gt (.small gt (readRule p (Read.subject u)
    (.unary (TreeScan.scan q) (lhs (Read.subject u)))
    (.unary (TreeScan.scan q) (rhs (Read.subject u))))) same
  exact .chainEq gt (.symm gt e) h.conjRight

def exclude (gt : 3 < slot.arity) (path : Part p t) (q : Program 3)
    (miss : Procedure slot Δ (off t u)) :
    Procedure slot Δ (TreeScan.enabled (asRule p) q (Read.subject u) (Read.context u)).neg := by
  refine .impElim (.impIntro (.impIntro ?_)) (path.pull gt (quiet gt miss))
  exact .impElim (.logical (.premise (.succ .zero)))
    (inspect gt p q (.logical (.premise .zero)))

structure Paths (p : Program 2) (A : Signed.Formula) (m : Nat) where
  succ : Part (Literal.gateCode Literal.successorBody) p
  param : ∀ j, j < m → Part (Specialize.gateCode A m j) p

def table (M : Model) (k : Nat) (init : Program 1) (send scanner : Program 3)
    (sites : List (Aux.F × Aux.Num)) (A : Signed.Formula) (m : Nat) :=
  Indexed.build (Blocked.successor (sites₀ := sites) M k init send scanner)
    (Blocked.parameter M k init send scanner A m) (List.range m)

def tablePaths (M : Model) (k : Nat) (init : Program 1) (send scanner : Program 3)
    (sites : List (Aux.F × Aux.Num)) (A : Signed.Formula) (m : Nat) :
    Paths (table M k init send scanner sites A m).key A m where
  succ := atBase (Blocked.successor (sites₀ := sites) M k init send scanner)
    (Blocked.parameter M k init send scanner A m) (List.range m)
  param _j lt := atRow (Blocked.successor (sites₀ := sites) M k init send scanner)
    (Blocked.parameter M k init send scanner A m) (List.range m) (List.mem_range.mpr lt)

def Paths.extend (h : Paths p A m) (e : Part p t) : Paths t A m :=
  ⟨h.succ.thenAt e,fun j lt => (h.param j lt).thenAt e⟩

end LiteralPass
end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
