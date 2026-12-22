import TimeTravelZF.CertificateSessionMinimumRestartEntry
import TimeTravelZF.CertificateSessionServiceRestart
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

namespace MinimumBody


def controllerRoutes (s : Suffix) (rest back : Program 3)
    (send : D.send = controllerSend D.k s.resume rest)
    (reply : D.reply = controllerReply D.k s.resume back) : Routes D s := by
  unfold controllerSend routeSpecial at send
  unfold controllerReply replySpecial at reply
  exact ⟨_, _, _, _, send, reply, rfl, rfl⟩

def searches (L : List Entry) : Suffix :=
  ⟨chain L, register L, request L⟩

theorem searches_cons (e : Entry) (L : List Entry) :
    searches (e :: L) = extend e (searches L) := rfl

def certifyList (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (L : List Entry) (restarts : ∀ e ∈ L, RestartAt slot D a table t e) :
    Procedure slot Δ (claim D a table t (searches L)) := by
  match L with
  | [] => exact nilClaim gt D a table t
  | e :: L =>
    have h := stepClaim (Δ := Δ) gt lt D a table t e (searches L)
    have head := singleOfRestart (Δ := Δ) (restarts e (List.mem_cons_self ..))
    have tail := certifyList gt lt L
      (fun x hx => restarts x (List.mem_cons_of_mem e hx))
    exact (h.impElim head).impElim tail

def entries (D : Session) (L : List Aux.F) := L.map (entry D)

def certifyEntries (room : SeedRoom D.k slot) (ret : Guarded.Return.Room D.k slot)
    (L : List Aux.F)
    (rows : ∀ A ∈ L, Slot.formulaPeak (MinimumRows.law D.k A Term.var) < slot.arity)
    (resume : ∀ A ∈ L, Slot.formulaPeak (resumeLaw D.k A Term.var) < slot.arity) :
    Procedure slot Δ (claim D a table t (searches (entries D L))) := by
  match L with
  | [] => exact nilClaim room.wide D a table t
  | A :: L =>
    have rule := stepClaim (Δ := Δ) room.wide room.fields D a table t
      (entry D A) (searches (entries D L))
    have start : RestartAt slot D a table t (entry D A) := restartEntry (D := D) (a := a) (table := table) (t := t) room ret A
      (rows A (List.mem_cons_self ..)) (resume A (List.mem_cons_self ..))
    have tail := certifyEntries room ret L
      (fun x hx => rows x (List.mem_cons_of_mem _ hx))
      (fun x hx => resume x (List.mem_cons_of_mem _ hx))
    exact (rule.impElim (singleOfRestart start)).impElim tail

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
