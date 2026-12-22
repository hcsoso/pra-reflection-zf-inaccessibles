import TimeTravelZF.CertificateSessionMinimumOpaqueCanonical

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
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
namespace MinimumBody
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances)
open Arithmetic.Certificate
open History.Generate (triple)


namespace Opaque

set_option maxRecDepth 9000
open MinimumFold
open Slot (compiled)
open Scan (cons)
open ScannerCode (fixedP)


open Assembly Scan
open Pattern (Slots)
open History.Generate.Command

namespace Render
variable {m j : Nat} {S : Slot 2} {Ξ : List (Formula 2)} {σ : Slots 2 m}



namespace Context


open AmbientData (decoder)
open AmbientData.FramePack (readSlot)
open Compile (x y p)

open AmbientData.FramePack (Decoded)
open Template (HistoryRow)

variable {xs param w g : Term 2} {s : Tail} {C : Codes}

def back (ready : Decoded Ξ m param w g σ S) (h : C.AtTail S Ξ xs param s) :
    C.AtTail (readSlot m S.arity param) Ξ xs param s where
  gate := h.gate.eqTrans (ready.symbols.heads _).symmEq
  next := h.next.eqTrans (ready.symbols.heads _).symmEq
  resume := h.resume.eqTrans (ready.symbols.heads _).symmEq

def finalClaim (gt : 3 < S.arity) (D : Session) (a table t : Term m) (L : HistoryInduction.Language)
    (ready : Decoded Ξ m param w g σ S) (h : C.AtTail S Ξ xs param s) :
    Proof Ξ (.eq ((program S.arity D a table t C L).result xs param)
      (S.form σ (claim D a table t s.view))) := by
  have eq := (canonical S.arity D a table t p).readClaim (Ξ := Ξ) C xs param
  rw [show (canonical S.arity D a table t p).rename (Scan.slots xs param) = canonical S.arity D a table t param from canonicalRename _ _ _ _ _ xs param] at eq
  have e := (canonical S.arity D a table t param).claimEq C gt (back ready h)
  exact eq.eqTrans (e.symmEq.eqTrans (ready.form _))

def transfer (gt : 3 < S.arity) (D : Session) (a table t : Term m) (L : HistoryInduction.Language)
    (ready : Decoded Ξ m param w g σ S) (h : C.AtTail S Ξ xs param s)
    (proof : HistoryRow L Ξ (.unary (decoder m).width param) (.unary (decoder m).context param)
      ((program S.arity D a table t C L).result xs param)) :
    HistoryRow L Ξ w g (S.form σ (claim D a table t s.view)) := by
  have row := (proof.cast (finalClaim gt D a table t L ready h)).context ready.context
  exact ⟨row.code,row.check.eqTrans (mapTwo .nodeCode ready.width (.refl _))⟩

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
