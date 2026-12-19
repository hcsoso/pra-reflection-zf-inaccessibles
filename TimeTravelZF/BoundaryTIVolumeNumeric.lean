import TimeTravelZF.BoundaryTIVolumeLaunch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu.Extended.Shared
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open TimeTravelZF.Inaccessible.Induction.Transfer.Index
open TimeTravelZF.Inaccessible.Induction.Transfer (Book)
open TimeTravelZF.Inaccessible.Induction.Transfer
open Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Reach)
variable {n k : Nat} {Δ : List (Formula n)} {init : Program 1} {rest : Program 3}
variable {u : Term n} {A₀ : Aux.F} {Γ : Aux.Ctx}
variable (b : Book) (base : Entry k init rest (rules k.pred))
variable {j : Idx} {p : List Bool}

def available {o m : Nat} {t₀ : Aux.Tree}
    (at₀ : Quoted.At k Δ u ⟨.witnessN A₀ t₀,o,m,Γ⟩)
    (path : Reach (Inaccessible.Induction.Transfer.Index.start j) p ⟨.witnessN A₀ t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (gate (build base (Volume.numbers b k)).key) u) :=
  covers base (row := .bind Γ A₀) (Volume.numbers b k)
    (Volume.fixedNumeric b path (List.mem_cons_self ..)) (recognized at₀)

def instanceAvailable {o m : Nat} {t₀ : Aux.Tree} {t : Aux.Num}
    (at₀ : Quoted.At k Δ u ⟨.instanceN A₀ t t₀,o,m,Γ⟩)
    (path : Reach (Inaccessible.Induction.Transfer.Index.start j) p ⟨.instanceN A₀ t t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (gate (build base (Volume.numbers b k)).key) u) :=
  covers base (row := .applyAt A₀ t) (Volume.numbers b k)
    (Volume.fixedNumeric b path (List.mem_cons_self ..)) (ApplyNumber.recognized at₀)


def newAvailable {o m : Nat} {t₀ : Aux.Tree}
    (at₀ : Quoted.At k Δ u ⟨.witnessN A₀ t₀,o,m,Γ⟩)
    (path : Reach (Volume.start b) p ⟨.witnessN A₀ t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (gate (build base (Volume.numbers b k)).key) u) :=
  covers base (row := .bind Γ A₀) (Volume.numbers b k)
    (Volume.numeric b path (List.mem_cons_self ..)) (recognized at₀)

def newInstanceAvailable {o m : Nat} {t₀ : Aux.Tree} {t : Aux.Num}
    (at₀ : Quoted.At k Δ u ⟨.instanceN A₀ t t₀,o,m,Γ⟩)
    (path : Reach (Volume.start b) p ⟨.instanceN A₀ t t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (gate (build base (Volume.numbers b k)).key) u) :=
  covers base (row := .applyAt A₀ t) (Volume.numbers b k)
    (Volume.numeric b path (List.mem_cons_self ..)) (ApplyNumber.recognized at₀)


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu.Extended.Shared
