import TimeTravelZF.CertificateRouteCargoScreen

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedWith carryWith carriedAt setJournal)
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



namespace Cycle
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
open Inaccessible.Induction.Provenance (nextRow)
open Arithmetic.Certificate



def overwrite (J : Formula n) : Formula n → Formula n
  | .conj h t => .conj h (setJournal J t)
  | A => A

theorem subWith (σ : Fin n → Term m) (J : Formula n) (cfg : Header n)
    (r : Row n) (table labels tape g shelf : Term n) :
    (carriedWith J k cfg r table labels tape g shelf).subst σ =
    carriedWith (J.subst σ) k (subHeader σ cfg) (subRow σ r) (table.subst σ)
      (labels.subst σ) (tape.subst σ) (g.subst σ) (shelf.subst σ) := by
  let M : Model := ⟨.atom (.eq .zero .zero), []⟩
  exact congrArg (overwrite (J.subst σ))
    (Full.subCarried σ M (.zero 3) .zero k cfg r table labels tape g shelf)

theorem subStart (σ : Fin 29 → Term n) (f : Program 1) (scanner : Program 3) (k : Nat) :
    (start k (fileAt f scanner)).subst σ =
      carriedWith (journal f scanner (σ 20) (σ 10)) k (Full.contextAt σ)
        (Full.decodeAll σ).current (σ 27) (σ 17) (σ 18) (σ 10) (σ 19) := by
  unfold start
  rw [subWith]
  have e : (fileAt f scanner).subst σ = journal f scanner (σ 20) (σ 10) := by
    simp only [fileAt,journal,Inputs.Archive.Entries.allAt,Inputs.passes,Inputs.bad,
      Travel.pair,size,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  rw [e]
  rfl

def selectMoving (A : Formula n) :=
  FamilyCode.right (FamilyCode.right (FamilyCode.right (FamilyCode.right (FamilyCode.left A))))

open TreeScan.Travel.Agreement.ProofTree.Depth

theorem subMotion (σ : Fin 29 → Term n) (k : Nat) :
    (FamilyCode.moving k).subst σ =
    let s := Full.decodeAll σ
    Formula.conj (moving k (σ 21) (σ 27) (σ 0) (σ 1) s.log s.frame s.body s.payload
      s.receiverTree s.argument s.argumentTree) (Deep.ok s.argumentTree) := by
  let M : Model := ⟨.atom (.eq .zero .zero), []⟩
  exact congrArg selectMoving (Full.subScheme σ M (.zero 3) (.zero 1) M.sentence k Term.var)

end Cycle
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded