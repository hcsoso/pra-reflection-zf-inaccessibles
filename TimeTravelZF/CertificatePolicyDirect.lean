import TimeTravelZF.CertificatePolicyFromOrdinary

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
open Frozen (rowSpec rowArgs subRowSpec running mounted loaded stored)
variable {N log vs cs : Term n} {init : Program 1} {emit decide rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → branchWord
open TimeTravelZF.PackedEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (emitCode updateCode)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open Frozen (launchQueue admitted)
variable {fallback : Program 3}
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog renaming free → baseFree, inst → baseInst, holds → baseHolds, rule → baseRule, schema → baseSchema, inspect → baseInspect
open Frozen (initialWord)
variable {fallback : Program 3}
namespace Direct

def journal (room : SeedRoom k slot) (lt : Slot.formulaPeak Entries.maskSchema < slot.arity)
    (src : Row n) (labels aux : Term n) (h : Procedure slot Δ (baseHolds M k scanner p g)) :
    Procedure slot Δ (Frozen.journal M k scanner (Travel.pair p (Frozen.contents src labels g aux)) g) := by
  have gt := room.wide
  let a := Travel.pair p (Frozen.contents src labels g aux)
  have e : Procedure slot Δ (.eq (Frozen.original a) g) :=
    .first room.fields (.second room.fields (.second room.fields
      (.second room.fields (.small gt (.refl a)))))
  exact join gt (Entries.packSource room _ h)
    (.chainEq gt (.binary gt _ (.small gt (.refl _))
      (.binary gt .pairCode (.small gt (.refl _)) e)) (Entries.masked lt g))

def rows (room : InputRoom k slot) (rest fallback : Program 3)
    (ready : Procedure slot Δ (History.ready k (History.header (M.input k p)) src))
    (data : Procedure slot Δ (carriedAt M scanner p k (History.header (M.input k p)) src tab labels tape log shelf))
    (sites : Procedure slot Δ (oldSites (admitted M k) log))
    (items : Procedure slot Δ (seedRows k (History.header (M.input k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs))
    (site : Procedure slot Δ (sourceSite M k scanner p tab pc x w₀ ctx src)) :
    Procedure slot Δ (startingRows M k rest fallback scanner p src tab pc x log labels tape w₀ shelf ctx vs cs) := by
  let run := runAt k (emitCode M k rest)
  let back := replyAt k (updateCode M k fallback)
  let aux := branchWord pc x w₀ ctx vs cs log shelf
  let pol := runningPolicy k (launchQueue k) (tickets k run) (updatesAt back)
  have available₀ := join room.wide ready data.conjLeft
  have journal := journal room.toSeedRoom room.mask src labels aux data.conjRight.conjLeft.conjRight.conjLeft
  have block := join room.wide journal sites
  exact join room.wide
    (loadRows room.toLoadRoom (launchQueue k) run back aux available₀ data.conjRight items
      block (Entries.combined room.toSeedRoom journal))
    (relocate room.toLoadRoom pol aux available₀ site log)


def first (room : InputRoom k slot) (rest fallback : Program 3)
    (ready : Procedure slot Δ (History.ready k (History.header (M.input k p)) src))
    (data : Procedure slot Δ (carriedAt M scanner p k (History.header (M.input k p)) src tab labels tape log shelf))
    (sites : Procedure slot Δ (oldSites (admitted M k) log))
    (items : Procedure slot Δ (seedRows k (History.header (M.input k p)).budget tab src.log src.board
      log labels tape w₀ ctx vs cs))
    (site : Procedure slot Δ (sourceSite M k scanner p tab pc x w₀ ctx src)) :
    let aux := branchWord pc x w₀ ctx vs cs log shelf
    let a := Travel.pair p (contents src labels log aux)
    Procedure slot Δ (Frozen.Registers.above M k (launchQueue k) rest fallback scanner a tab .zero) := by
  let aux := branchWord pc x w₀ ctx vs cs log shelf
  let a := Travel.pair p (contents src labels log aux)
  let z := initialWord pc x log labels tape w₀ shelf ctx vs cs
  have branch := install room.toSeedRoom (rows room rest fallback ready data sites items site)
  have reg := Slot.put slot M (i := .zero) (pc := pc) (x := x) (log := log) (labels := labels)
    (tape := tape) (w₀ := w₀) (shelf := shelf) (ctx := ctx) (xs := vs) (cs := cs)
    (u := z) room.wide room.fields (.small room.wide (.refl z)) branch
  refine .introduce room.wide z ?_
  simp only [Formula.instantiate,Frozen.Registers.subWitness,dropRise,Term.subst,Fin.cases_zero]
  exact join room.wide reg (slot.floor room.wide _)

end Direct

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
