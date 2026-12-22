import TimeTravelZF.CertificateSessionMinimumOpaqueCanonical
import TimeTravelZF.CertificateSessionMinimumStandard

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


open Pattern (eval)
open Pattern.Standard (holds sat sound add)

variable (C : Codes) (S : Slot 2) (e : Head)
def hypotheses := [
  Formula.eq (.binary C.gateSearch.test (.var (n := 2) 0) p) (S.code e.gate),
  Formula.eq (.binary C.nextSearch.test (.var 0) p) (S.code e.check),
  Formula.eq (.binary C.resumeSearch.test (.var 0) p) (S.code e.physical),
  Formula.eq (.binary C.nextSearch.take (.var 0) p) (S.code e.next),
  Formula.eq (.binary C.resumeSearch.take (.var 0) p) (S.code e.resume)]

def fromHypotheses : C.AtHead S (hypotheses C S e) (.var 0) p e where
  gate := Proof.logical (.premise .zero)
  check := Proof.logical (.premise (.succ .zero))
  physical := Proof.logical (.premise (.succ (.succ .zero)))
  next := Proof.logical (.premise (.succ (.succ (.succ .zero))))
  resume := Proof.logical (.premise (.succ (.succ (.succ (.succ .zero)))))

theorem semantic (d : Nat) (wide : 3 < d) (D : Session) (a table t : Term m)
    (L : HistoryInduction.Language) (ρ : Fin 2 → Nat)
    (h : sat ρ (hypotheses C (readSlot m d p) e)) :
    eval ρ ((readSlot m d p).form ((decoder m).slots p) (witness D a table t e)) =
      eval ρ ((program d D a table t C L).witness (.var 0) p) := by
  let r := canonical d D a table t p
  have agree : Agreement r (r.rename (Scan.slots (.var 0) p)) := by
    rw [show r.rename (Scan.slots (.var 0) p) = r from canonicalRename d D a table t _ p]
    exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact sound (r.entryEq r C (decoder m) L wide (fromHypotheses C r.S e) agree) ρ h

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
