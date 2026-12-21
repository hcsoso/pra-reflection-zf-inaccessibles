import TimeTravelZF.CertificateRouteCargoCycle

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedWith carryWith)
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

def start (k : Nat) (J : Formula 29) :=
  let s := Full.decodeAll Term.var
  carriedWith J k (Full.contextAt Term.var) s.current (.var 27) (.var 17) (.var 18) s.log (.var 19)

def finish (k : Nat) (J : Formula 29) :=
  let s := Full.decodeAll Term.var
  let cfg := Full.contextAt Term.var
  carriedWith J k cfg (nextRow k cfg s.current s.receiverTree) (.var 27)
    (padLabels (.var 17) 2) (padLabels (.var 18) 2) s.log (.var 19)

def law (k : Nat) : Formula 29 :=
  .imp (FamilyCode.moving k) (.imp (start k (.eq .zero .zero)) (finish k (.eq .zero .zero)))

def proof (k : Nat) : Proof [] (law k) := by
  let s := Full.decodeAll Term.var
  let cfg := Full.contextAt Term.var
  refine .impIntro (.impIntro ?_)
  have h : Proof [start k (.eq .zero .zero),FamilyCode.moving k] (FamilyCode.moving k) :=
    .logical (.premise (.succ .zero))
  exact carryWith (J := (.eq .zero .zero)) (k := k) (cfg := cfg) (src := s.current)
    (table := .var 27) (g := s.log) (u := s.frame) (f := s.body) (x := s.payload)
    (c := s.receiverTree) (v := s.argument) (l := s.argumentTree)
    h.conjLeft (.logical (.premise .zero))


def changeJournal {A B C D J K : Formula n} (gt : 3 < slot.arity)
    (h : Procedure slot Δ (.conj A (.conj (.conj B (.conj J C)) D)))
    (j : Procedure slot Δ K) :
    Procedure slot Δ (.conj A (.conj (.conj B (.conj K C)) D)) :=
  join gt h.conjLeft (join gt
    (join gt h.conjRight.conjLeft.conjLeft (join gt j h.conjRight.conjLeft.conjRight.conjRight))
    h.conjRight.conjRight)

def transfer (gt : 3 < slot.arity) (bound : Slot.formulaPeak (law k) < slot.arity)
    (σ : Fin 29 → Term n) (J : Formula 29)
    (args : Procedure slot Δ ((FamilyCode.moving k).subst σ))
    (old : Procedure slot Δ ((start k J).subst σ)) :
    Procedure slot Δ ((finish k J).subst σ) := by
  have p := Procedure.fixed (slot := slot) (Γ := Δ) σ (proof k) bound
  have small : Procedure slot Δ ((start k (.eq .zero .zero)).subst σ) :=
    changeJournal gt old (.small gt (.refl _))
  have next := (p.impElim args).impElim small
  exact changeJournal gt next old.conjRight.conjLeft.conjRight.conjLeft

end Cycle
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded