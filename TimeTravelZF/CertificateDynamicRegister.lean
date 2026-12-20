import TimeTravelZF.CertificateDynamicSubst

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (twin carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing renaming stored → fixedStore
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
variable {site : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Synthesis renaming request → requestWord
open Frozen (requestInit resumeAt)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block renaming queued → queueAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (supplied)
open Guarded.Return (Room members supply firstPair command commandSchema)
variable {φ : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
variable {i args vals certs origin a₀ table t : Term n} {fallback : Program 3}

def schema (f site : Program 1) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) : Formula 13 :=
  readyAt f site k init rest fallback scanner
    (.var 11) (.var 0) (.var 12) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)

def values (i log labels tape w shelf args vals certs φ origin a table : Term n) : Fin 13 → Term n :=
  (Fin.cases i (Fin.cases log (Fin.cases labels (Fin.cases tape (Fin.cases w (Fin.cases shelf (Fin.cases args (Fin.cases vals (Fin.cases certs (Fin.cases φ (Fin.cases origin (Fin.cases a (Fin.cases table Fin.elim0)))))))))))))

theorem inst (f site : Program 1) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs φ origin : Term n) :
    (schema f site k init rest fallback scanner).subst (values i log labels tape w shelf args vals certs φ origin a table) =
      readyAt f site k init rest fallback scanner a i table log labels tape w shelf args vals certs φ origin := by
  unfold schema
  rw [subReady]
  rfl

def state (f site : Program 1) (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table t : Term n) :=
  readyAt f site k init rest fallback scanner a (clock t) table (fst (papers t)) (snd (papers t))
    (fst (localData t)) (fst (snd (localData t))) (snd (snd (localData t)))
    (fst (fst (clauses t))) (snd (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def putReturn (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (eq : Procedure slot Δ (.eq t (returnWord i log labels tape w₀ shelf args vals certs φ origin)))
    (old : Procedure slot Δ (readyAt f site k init rest fallback scanner a₀ i table log labels tape w₀ shelf args vals certs φ origin)) :
    Procedure slot Δ (state f site k init rest fallback scanner a₀ table t) := by
  have top := Procedure.first lt eq
  have pages := Procedure.second lt top
  have data := Procedure.first lt (Procedure.second lt eq)
  have ctx := Procedure.second lt data
  have more := Procedure.second lt (Procedure.second lt eq)
  have args₀ := Procedure.first lt more
  have rest₀ := Procedure.second lt more
  have dest := Procedure.second lt rest₀
  unfold state at ⊢
  rw [← inst] at old ⊢
  refine Procedure.transport (schema f site k init rest fallback scanner) gt ?_ old
  exact Procedure.consEq (Procedure.symm gt (Procedure.first lt top)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt pages)) (Procedure.consEq (Procedure.symm gt (Procedure.second lt pages)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt data))
    (Procedure.consEq (Procedure.symm gt (Procedure.first lt ctx)) (Procedure.consEq (Procedure.symm gt (Procedure.second lt ctx)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt args₀))
    (Procedure.consEq (Procedure.symm gt (Procedure.second lt args₀)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt rest₀)) (Procedure.consEq (Procedure.symm gt (Procedure.first lt dest))
    (Procedure.consEq (Procedure.symm gt (Procedure.second lt dest)) (Procedure.consEq (.small gt (.refl _)) (Procedure.consEq (.small gt (.refl _)) (fun j => Fin.elim0 j)))))))))))))

def takeReturn (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (eq : Procedure slot Δ (.eq t (returnWord i log labels tape w₀ shelf args vals certs φ origin)))
    (old : Procedure slot Δ (state f site k init rest fallback scanner a₀ table t)) :
    Procedure slot Δ (readyAt f site k init rest fallback scanner a₀ i table log labels tape w₀ shelf args vals certs φ origin) := by
  have top := Procedure.first lt eq
  have pages := Procedure.second lt top
  have data := Procedure.first lt (Procedure.second lt eq)
  have ctx := Procedure.second lt data
  have more := Procedure.second lt (Procedure.second lt eq)
  have args₀ := Procedure.first lt more
  have rest₀ := Procedure.second lt more
  have dest := Procedure.second lt rest₀
  unfold state at old
  rw [← inst] at old ⊢
  refine Procedure.transport (schema f site k init rest fallback scanner) gt ?_ old
  exact Procedure.consEq (Procedure.first lt top) (Procedure.consEq (Procedure.first lt pages) (Procedure.consEq (Procedure.second lt pages) (Procedure.consEq (Procedure.first lt data)
    (Procedure.consEq (Procedure.first lt ctx) (Procedure.consEq (Procedure.second lt ctx) (Procedure.consEq (Procedure.first lt args₀)
    (Procedure.consEq (Procedure.second lt args₀) (Procedure.consEq (Procedure.first lt rest₀) (Procedure.consEq (Procedure.first lt dest)
    (Procedure.consEq (Procedure.second lt dest) (Procedure.consEq (.small gt (.refl _)) (Procedure.consEq (.small gt (.refl _)) (fun j => Fin.elim0 j)))))))))))))

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
