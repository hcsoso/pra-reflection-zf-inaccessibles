import TimeTravelZF.CertificateScanTableLiteralPaths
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

namespace MatrixRead
variable (v : Inaccessible.Induction.Transfer.Book)

def lookup := Volume.lookup v (Volume.entries v)
def child : Term n := TreeScan.lowered (ClosedUse.raw v.closed)
def item : Term n := ClosedUse.form v.bad

def fact (y z : Term n) := quoteFacts (lookup v) (child v) (TreeScan.push (item v) .zero) y z

def rootProof (y z : Term n) : Proof [] (fact v y z) :=
  .conjIntro (Library.lowerLive _) (.conjIntro
    ((lowerContext _).eqTrans (ClosedUse.rawCtx v.closed))
    (Volume.intro v (Volume.entries v) [] y z (Library.rootPath _) (.refl _)))

def parse (x g y z : Term n) :=
  Formula.imp (Dynamic.Session.UnaryRead.readAt (ClosedUse.rule v.closed) x g y z)
    (.conj (.eq x (ClosedUse.cell v.closed g)) (TreeScan.present g (item v)))

def parseProof (x g y z : Term n) : Proof [] (parse v x g y z) := by
  let B := Dynamic.Session.UnaryRead.readAt (ClosedUse.rule v.closed) x g y z
  have h : Proof [B] B := .logical (.premise .zero)
  exact .impIntro ((ClosedUse.test v.closed x g y z (.conjLeft h)).elim (.conjRight h))

def law (σ : Fin 4 → Term n) :=
  Formula.conj (fact v (σ 2) (σ 3)) (parse v (σ 0) (σ 1) (σ 2) (σ 3))

def proof (σ : Fin 4 → Term n) : Proof [] (law v σ) :=
  .conjIntro (rootProof v _ _) (parseProof v _ _ _ _)

theorem lawSub (σ : Fin 4 → Term n) : (law v Term.var).subst σ = law v σ := by
  simp only [law,fact,quoteFacts,nonzeroTerm,Formula.neg,child,item,parse,Dynamic.Session.UnaryRead.readAt,
    ClosedUse.cell,ClosedUse.raw,ClosedUse.form,TreeScan.push,TreeScan.present,TreeScan.lowered,
    unaryCell,Stock.cellTerm,tagTerm,TreeScan.ctx,TreeScan.fields,hd,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,numberSubst]
  all_goals rfl

def instantiate (bound : Slot.formulaPeak (law v Term.var) < slot.arity) (x g y z : Term n) :
    Procedure slot Δ (law v (Fin.cases x (input g y z))) := by
  rw [← lawSub]
  exact .fixed _ (proof v _) bound

def checked (space : Space slot) (bound : Slot.formulaPeak (law v Term.var) < slot.arity)
    (q : Program 3) : Procedure slot Δ
      (TreeScan.provesAt (overlay q (lookup v)) (child v) (TreeScan.push (item v) .zero)) :=
  quoted space q (lookup v) (instantiate v bound .zero .zero _ _).conjLeft

def reject (room : Slot.ScanRoom slot) (bound : Slot.formulaPeak (law v Term.var) < slot.arity)
    (q inner : Program 3)
    (off : Procedure slot Δ (restriction (overlay q (lookup v)) x g).neg) :
    Procedure slot Δ (TreeScan.enabled (ClosedUse.rule v.closed) inner x g).neg := by
  have gt := room.scan.wide
  refine .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))) off
  apply Dynamic.Session.BookRead.singleton gt room.books.cell (f := item v) (l := child v)
  have parsed := (instantiate (Δ := TreeScan.enabled (ClosedUse.rule v.closed) inner x g ::
    (restriction (overlay q (lookup v)) x g).neg :: Δ)
    v bound x g (.unary (TreeScan.scan inner) (TreeScan.lhs x))
    (.unary (TreeScan.scan inner) (TreeScan.rhs x))).conjRight.impElim (.logical (.premise .zero))
  exact join gt parsed.conjLeft (join gt parsed.conjRight (checked v room.scan bound q))

end MatrixRead
end LiteralPass
end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
