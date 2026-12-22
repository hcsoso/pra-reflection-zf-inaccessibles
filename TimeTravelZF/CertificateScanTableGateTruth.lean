import TimeTravelZF.CertificateScanTableGateElim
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

def truthAt (u : Term n) :=
  let t := snd (snd u)
  Truth.checked (fst (Replay.data t)) (Read.context u)
    (snd (Replay.inputs t)) (fst (Replay.evidence t))

def truthRule (k : Nat) (σ : Fin 13 → Term n) :=
  Formula.imp (SetBirth.Loaded.ArithmeticSeed.rows k (σ 0) (σ 4) (σ 1) (σ 2)
    (σ 7) (σ 5) (σ 6) (σ 9) (σ 10) (σ 11) (σ 12))
    (Truth.checked (σ 9) (σ 10) (σ 11) (σ 12))

def truthProof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (truthRule k σ) := by
  refine .impIntro ?_
  have h : Proof [SetBirth.Loaded.ArithmeticSeed.rows k (σ 0) (σ 4) (σ 1) (σ 2)
      (σ 7) (σ 5) (σ 6) (σ 9) (σ 10) (σ 11) (σ 12)]
      (SetBirth.Loaded.ArithmeticSeed.rows k (σ 0) (σ 4) (σ 1) (σ 2)
      (σ 7) (σ 5) (σ 6) (σ 9) (σ 10) (σ 11) (σ 12)) := .logical (.premise .zero)
  exact Numeric.ArithmeticLeaf.truth (k := k) (N := σ 0) (table := σ 4) (p := σ 1) (b := σ 2)
    (log := σ 7) (bound := size (σ 7)) (labels := σ 5)
    (.conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft h.conjRight.conjRight.conjLeft))

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross


theorem truthSub (σ : Fin 13 → Term n) : (truthRule k Term.var).subst σ = truthRule k σ := by
  simp only [truthRule,Formula.subst]
  (subst_formulas SetBirth.Loaded.ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned
    Vault.checked Truth.checked)
  all_goals rfl

def truthApply (cap : Slot.formulaPeak (truthRule k Term.var) < slot.arity)
    (σ : Fin 13 → Term n) : Procedure slot Δ (truthRule k σ) := by
  rw [← truthSub]
  exact .fixed σ (truthProof k _) cap

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
