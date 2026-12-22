import TimeTravelZF.CertificateDynamicReturn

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
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit (supplied)
open Guarded.Return (Room members supply firstPair command commandSchema)
variable {φ : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Output (substRequest)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Redirect renaming outputs → redirectOutputs
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (queued)
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming reg → mixedReg, action → mixedAction
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming saved → savedAt, run → runControl
open Launch
open Target (savedPage)

theorem packedSub (σ : Fin n → Term m) (f : Program 1) (k : Nat) (a : Term n) :
    (packed f k a).subst σ = packed f k (a.subst σ) := by
  simp only [packed,startInput,Launch.root,packInput,limit,Launch.amount,BankSeed.log,BankSeed.board,BankSeed.before,BankSeed.priorPages,
    BankSeed.tape,BankSeed.births,Permanent.insert,insertLabel,level,pages,Permanent.second,Permanent.first,Permanent.opening,
    Permanent.table,afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,
    savedPage,chargedBody,Target.body,Target.pair,parts,companions,addMove,
    Action.tag,Source.cell,Permanent.roof,batch,Travel.pair,fst,snd,Term.subst_binary,Term.subst_unary,
    Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst]

theorem subL (σ : Fin n → Term m) (A : Formula n) :
    (takeL A).subst σ = takeL (A.subst σ) := by cases A <;> rfl

theorem subR (σ : Fin n → Term m) (A : Formula n) :
    (takeR A).subst σ = takeR (A.subst σ) := by cases A <;> rfl

theorem rowSub (σ : Fin n → Term m) (N P b p tab labels tape g shelf w ctx vs cs : Term n) :
    (fun idx => (Frozen.rowArgs N P b p tab labels tape g shelf w ctx vs cs idx).subst σ) =
    Frozen.rowArgs (N.subst σ) (P.subst σ) (b.subst σ) (p.subst σ) (tab.subst σ)
      (labels.subst σ) (tape.subst σ) (g.subst σ) (shelf.subst σ) (w.subst σ)
      (ctx.subst σ) (vs.subst σ) (cs.subst σ) := by
  funext j
  obtain ⟨j,h⟩ := j
  cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => omega

theorem subReady (σ : Fin n → Term m) (f site : Program 1) (k : Nat) (init : Program 1)
    (rest fallback scanner : Program 3) (a i table log labels tape w shelf args vals certs φ origin : Term n) :
    (readyAt f site k init rest fallback scanner a i table log labels tape w shelf args vals certs φ origin).subst σ =
    readyAt f site k init rest fallback scanner (a.subst σ) (i.subst σ) (table.subst σ) (log.subst σ)
      (labels.subst σ) (tape.subst σ) (w.subst σ) (shelf.subst σ) (args.subst σ) (vals.subst σ)
      (certs.subst σ) (φ.subst σ) (origin.subst σ) := by
  simp only [readyAt,loadedAt,subL,subR,subRows,rowSub,Entries.Variable.checked,
    Inputs.Archive.Entries.allAt,Inputs.passes,Inputs.bad,oldSites,tagTape,
    observedSupply,redirectOutputs,mixedAction,Formula.neg,Term.subst_ternary,substRequest,queued,savedAt,runControl,mixedReg,
    now,Generate.decode,reg,History.header,packedSub,Internal.lower,Travel.mem,Exit.neg,TreeScan.push,
    size,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
