import TimeTravelZF.CertificateScanTableGateSource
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

def partDownLeaf (root : Entry sites M k init (Numeric.DownLeaf.chain rest) scanner)
    {op : Numeric.DownLeaf.Op} {o m : Nat} {Γ : Aux.Ctx}
    (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (DownLeaf.install (rest := rest) root book).key := by
  have e : Numeric.DownLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (DownLeaf.load M k init rest scanner)
    (Indexed.keys Numeric.DownLeaf.extract book k) (Indexed.found _ loc e)
  have ident : (DownLeaf.load (sites₀ := sites) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    unfold DownLeaf.load
    rw [dite_eq_left ok]
    rfl
  rw [ident] at h
  exact h

def partGapLeaf (root : Entry sites M k init (Numeric.GapLeaf.chain rest) scanner)
    {op : Numeric.GapLeaf.Op} {o m : Nat} {Γ : Aux.Ctx}
    (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (GapLeaf.install (rest := rest) root book).key := by
  have e : Numeric.GapLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (GapLeaf.load M k init rest scanner)
    (Indexed.keys Numeric.GapLeaf.extract book k) (Indexed.found _ loc e)
  have ident : (GapLeaf.load (sites₀ := sites) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    unfold GapLeaf.load
    rw [dite_eq_left ok]
    rfl
  rw [ident] at h
  exact h

def partGraphLeaf (root : Entry sites M k init (Numeric.ArithmeticLeaf.extra (Numeric.GraphLeaf.graph rest)) scanner)
    {op : Numeric.GraphLeaf.Step} {o m : Nat} {Γ : Aux.Ctx}
    (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (GraphLeaf.install (rest := rest) root book).key := by
  have e : Numeric.GraphLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (GraphLeaf.load M k init rest scanner)
    (Indexed.keys Numeric.GraphLeaf.extract book k) (Indexed.found _ loc e)
  have ident : (GraphLeaf.load (sites₀ := sites) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    unfold GraphLeaf.load
    rw [dite_eq_left ok]
    rfl
  rw [ident] at h
  exact h

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
