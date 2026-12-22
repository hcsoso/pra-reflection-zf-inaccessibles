import TimeTravelZF.CertificateSessionHistoryStartDispatch

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Inaccessible.Induction.Transfer
open Blocked (Entry)
open TreeScan.Library
variable {k : Nat} {sites : List (Aux.F × Aux.Num)} {M : Model} {init : Program 1} {rest scanner : Program 3}
namespace Call
variable (c : Call n)

def proofFor (slot : Slot 2) (Δ : List (Formula n)) (e : Entry sites M k init rest scanner) :=
  Procedure slot Δ (c.rejects e.key e.reply)

def joinEntries (room : MenuRoom slot) (e b : Entry sites M k init rest scanner)
    (left : c.proofFor slot Δ e) (right : c.proofFor slot Δ b) :
    c.proofFor slot Δ (Blocked.first e b) :=
  ((c.combineRule room e.key b.key e.reply b.reply).impElim left).impElim right

def indexed {K : Type} (room : MenuRoom slot) (b : Entry sites M k init rest scanner)
    (load : K → Entry sites M k init rest scanner) (rows : List K)
    (base : c.proofFor slot Δ b) (read : ∀ e ∈ rows, c.proofFor slot Δ (load e)) :
    c.proofFor slot Δ (Blocked.Indexed.build b load rows) := by
  match rows with
  | [] => exact base
  | e :: rest₀ =>
    exact c.joinEntries room (load e) (Blocked.Indexed.build b load rest₀)
      (read e (List.mem_cons_self ..))
      (indexed room b load rest₀ base (fun e' h => read e' (List.mem_cons_of_mem _ h)))
termination_by structural rows

def numbers (room : MenuRoom slot) (b : Entry sites M k init rest scanner)
    (rows : List Menu.Key) (base : c.proofFor slot Δ b)
    (read : ∀ e ∈ rows, c.proofFor slot Δ (Blocked.onKey (sites₀ := sites) M k init rest scanner e)) :
    c.proofFor slot Δ (Blocked.build b rows) :=
  c.indexed room b (Blocked.onKey M k init rest scanner) rows base read

open Blocked.ArithmeticLeaf (compile single)
open Numeric.ArithmeticLeaf (extra)

def stock (room : MenuRoom slot) (b : Entry sites M k init (extra rest) scanner)
    (rows : List Stock.Entry) (ok : Stock.Valid rows)
    (base : c.proofFor slot Δ b)
    (read : ∀ e, (h : e ∈ rows) →
      c.proofFor slot Δ (single (sites₀ := sites) M k init rest scanner e (ok e h)).entry) :
    c.proofFor slot Δ (compile (rest := rest) b rows ok).entry := by
  match rows with
  | [] => exact base
  | e :: rest₀ =>
    have good : Stock.Valid rest₀ := fun a h => ok a (List.mem_cons_of_mem _ h)
    let first := single (sites₀ := sites) M k init rest scanner e (ok e (List.mem_cons_self ..))
    let more := compile (rest := rest) b rest₀ good
    exact c.joinEntries room first.entry more.entry (read e (List.mem_cons_self ..))
      (stock room b rest₀ good base (fun a h => read a (List.mem_cons_of_mem _ h)))
termination_by structural rows

end Call

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
