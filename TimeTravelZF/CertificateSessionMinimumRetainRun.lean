import TimeTravelZF.CertificateSessionMinimumLockFinish

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
open Program PRLogic PRA Scan Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}

/-- The second check keeps the first list or replaces it by the empty
    list. Recompute the first parameter on that final list. -/
def retain (first params second other : Program 2) (xs z : Term n)
    (prior : Proof Δ (Filter.good base first xs (parameter params xs z))) :
    let ys := selected second other xs z
    Proof Δ (Filter.good base first ys (parameter params ys z)) := by
  let A := Formula.eq (flag second other xs z) .one
  refine TreeScan.Orient.split A ?_ ?_
  · have yes : Proof (A :: Δ) A := .logical (.premise .zero)
    exact (transfer first params (z := z) (RootCode.yes xs .zero yes)).eqTrans (PRA.under A prior)
  · have no : Proof (A.neg :: Δ) A.neg := .logical (.premise .zero)
    exact (transfer first params (z := z) (RootCode.no xs .zero no)).eqTrans
      (nil first (parameter params .zero z))

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate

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


variable {w g : Term 2} {s : Tail} (D : Session) (a table t : Term m) (C : Codes)
variable (L : HistoryInduction.Language) (R pack : Program 2) (raw data : Term 2)

def runAccepted
    (valid : Proof Ξ (Filter.good Candidate.base (Candidate.check (program S.arity D a table t C L) R)
      raw (Candidate.parameter pack raw data)))
    (wide : 7 < S.arity) (lt : Slot.peak GateCode.fallback < S.arity)
    (common : (canonical S.arity D a table t p).Fixed (trial C m S.arity))
    (ready : Decoded Ξ m
      (Candidate.parameter pack raw data)
      w g σ S)
    (markers : C.AtTail S Ξ
      raw
      (Candidate.parameter pack raw data) s) :
    HistoryRow L Ξ w g (S.form σ (claim D a table t s.view)) :=
  transfer (by omega) D a table t L ready markers
    ((Candidate.install (program S.arity D a table t C L) R).generate
      (instantiate S.arity D a table t C L R wide lt common).templates valid)

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
