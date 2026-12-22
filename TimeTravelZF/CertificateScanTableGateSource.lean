import TimeTravelZF.CertificateScanTableGatePart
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

def partLeast (root : Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)
    {op : Numeric.LeastLeaf.Op} {o m : Nat} {Γ : Aux.Ctx}
    (eq : M.catalogue = Volume.bodies book) (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (Least.install (rest := rest) root).key := by
  have e : Numeric.LeastLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (Least.load M k init rest scanner)
    (Indexed.keys Numeric.LeastLeaf.extract book k) (Indexed.found _ loc e)
  have ident : (Least.load (sites₀ := Volume.sites book) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    have both := Least.minimumCovered loc
    have mem : op.predicate ∈ M.catalogue := eq.symm ▸ both.2
    unfold Least.load
    rw [dite_eq_left (And.intro ok (And.intro both.1 mem))]
    rfl
  rw [ident] at h
  exact h

def partRegular (root : Entry sites M k init (Numeric.RegularLeaf.chain k rest) scanner)
    {op : Numeric.RegularLeaf.Op} {o m : Nat} {Γ : Aux.Ctx}
    (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (Regular.install (rest := rest) root book).key := by
  have e : Numeric.RegularLeaf.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (Regular.load M k init rest scanner)
    (Indexed.keys Numeric.RegularLeaf.extract book k) (Indexed.found _ loc e)
  have ident : (Regular.load (sites₀ := sites) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    unfold Regular.load
    rw [dite_eq_left ok]
    rfl
  rw [ident] at h
  exact h

def partUpRow (root : Entry sites M k init (Numeric.UpRow.chain k rest) scanner)
    {op : Numeric.UpRow.Op} {o m : Nat} {Γ : Aux.Ctx}
    (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (UpRow.install (rest := rest) root book).key := by
  have e : Numeric.UpRow.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (UpRow.load M k init rest scanner)
    (Indexed.keys Numeric.UpRow.extract book k) (Indexed.found _ loc e)
  have ident : (UpRow.load (sites₀ := sites) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    unfold UpRow.load
    rw [dite_eq_left ok]
    rfl
  rw [ident] at h
  exact h

def partSupplyRow (root : Entry sites M k init (Numeric.SupplyRow.chain k rest) scanner)
    {op : Numeric.SupplyRow.Op} {o m : Nat} {Γ : Aux.Ctx}
    (loc : Listed k book ⟨op.tree,o,m,Γ⟩)
    (ok : op.tree.check o m Γ = true) :
    Part (op.siteKey Γ) (SupplyRow.install (rest := rest) root book).key := by
  have e : Numeric.SupplyRow.extract ⟨op.tree,o,m,Γ⟩ = some (op,o,m,Γ) := by cases op <;> rfl
  have h := atRow root (SupplyRow.load M k init rest scanner)
    (Indexed.keys Numeric.SupplyRow.extract book k) (Indexed.found _ loc e)
  have ident : (SupplyRow.load (sites₀ := sites) M k init rest scanner
      (op,o,m,Γ)).key = op.siteKey Γ := by
    unfold SupplyRow.load
    rw [dite_eq_left ok]
    rfl
  rw [ident] at h
  exact h

end NumberGate

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
