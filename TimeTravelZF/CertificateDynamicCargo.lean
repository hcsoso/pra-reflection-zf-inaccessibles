import TimeTravelZF.CertificateDynamicBoot

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

open Inaccessible.Induction.Transfer.Funded
open Travel.Funding (depth demand required)
open Theory.Compile (asserted)
open Script.Scan
variable {M : Model} {p data : Term n}

variable {src : Row n} {labels extra u : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → packedSite
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → sourceSite
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.baseCode)
open Frozen (contents)
variable {tab pc x w₀ ctx shelf tape aux : Term n} {scanner : Program 3}
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming records → activeRecords
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → runningPolicy
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open Frozen (rowSpec subRowSpec running mounted loaded stored)
variable {N log vs cs : Term n} {init : Program 1} {emit decide rest back : Program 3}

namespace Dynamic
open Arithmetic.Certificate.Symbolic (file journal)
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {f : Program 1}


def cargoAt (f : Program 1) (scanner : Program 3) (a : Term n) (k : Nat)
    (N table p b labels tape log shelf : Term n) :=
  Formula.conj (file k f scanner a N table p labels tape log shelf)
    (.conj (filtered k N p b labels log) (fundedPages k labels tape N p table log))

def rows (f : Program 1) (scanner : Program 3) (k : Nat) (σ : Fin 13 → Term n) :=
  Formula.conj (cargoAt f scanner (σ 3) k (σ 0) (σ 4) (σ 1) (σ 2) (σ 5) (σ 6) (σ 7) (σ 8))
    (seedRows k (σ 0) (σ 4) (σ 1) (σ 2) (σ 7) (σ 5) (σ 6) (σ 9) (σ 10) (σ 11) (σ 12))

theorem atModel (M : Model) (scanner : Program 3) (k : Nat) (σ : Fin 13 → Term n) :
    rows (M.fuel k) scanner k σ = rowSpec M scanner k σ := rfl

/-- Replace just the source journal. The other conjuncts do not reference fuel. -/
def replaceLog (J : Formula n) : Formula n → Formula n
  | .conj (.conj (.conj s (.conj _ r)) v) t => .conj (.conj (.conj s (.conj J r)) v) t
  | A => A

theorem subRows (f : Program 1) (scanner : Program 3) (k : Nat) (σ : Fin 13 → Term n)
    (τ : Fin n → Term m) :
    (rows f scanner k σ).subst τ = rows f scanner k (fun idx => (σ idx).subst τ) := by
  let B : Model := ⟨.atom (.eq .zero .zero), []⟩
  let J := journal f scanner (σ 3) (σ 7)
  have sub : J.subst τ = journal f scanner ((σ 3).subst τ) ((σ 7).subst τ) := by
    simp only [J,journal,Inputs.Archive.Entries.allAt,Inputs.passes,Inputs.bad,Travel.pair,size,
      Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]
  change replaceLog (J.subst τ) ((rowSpec B scanner k σ).subst τ) = _
  rw [sub,subRowSpec]
  rfl

def relocate (gt : 3 < slot.arity) {N' pages board pages' board' : Term n}
    (budget : Procedure slot Δ (.eq N' N)) (logs : Procedure slot Δ (.eq pages' pages)) (boards : Procedure slot Δ (.eq board' board))
    (files : Procedure slot Δ (cargoAt f scanner p k N tab pages board labels tape log shelf))
    (items : Procedure slot Δ (seedRows k N tab pages board log labels tape w₀ ctx vs cs)) :
    Procedure slot Δ (rows f scanner k (Frozen.rowArgs N' pages' board' p tab labels tape log shelf w₀ ctx vs cs)) := by
  let σ := Frozen.rowArgs N pages board p tab labels tape log shelf w₀ ctx vs cs
  let τ := Frozen.rowArgs N' pages' board' p tab labels tape log shelf w₀ ctx vs cs
  have e (idx : Fin 13) : Procedure slot Δ (.eq (σ idx) (τ idx)) := by
    unfold σ τ Frozen.rowArgs
    split
    · exact Procedure.symm gt budget
    split
    · exact Procedure.symm gt logs
    split
    · exact Procedure.symm gt boards
    exact .small gt (.refl _)
  have old : Procedure slot Δ ((rows f scanner k Term.var).subst σ) := by
    rw [subRows]
    exact join gt files items
  have fresh := Procedure.transport _ gt e old
  rw [subRows] at fresh
  exact fresh


end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
