import TimeTravelZF.CertificateSessionMinimumOpaqueFixed
import TimeTravelZF.CertificateSessionMinimumTrial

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
variable (d : Nat) (D : Session) (a table t : Term m) (C : Codes)

def canonical (p : Term 2) : Context m :=
  ⟨readSlot m d p,(decoder m).slots p,D,a,table,t⟩

theorem canonicalRename (x p : Term 2) :
    (canonical d D a table t (.var 1)).rename (Scan.slots x p) =
      canonical d D a table t p := by
  unfold canonical rename
  simp only [AmbientData.FramePack.substitute]
  have e : Pattern.replace (Scan.slots x p) ((decoder m).slots (.var 1)) = (decoder m).slots p := by
    funext k i
    exact (decoder m).subst _ _ k i
  rw [e]
  rfl

def program (L : HistoryInduction.Language) :=
  (canonical d D a table t p).scheme C (decoder m) L

def trial (C : Codes) (m d : Nat) :=
  Slot.Trial.extend C x y p (readSlot m d p)

def instantiate (L : HistoryInduction.Language) (R : Program 2) (wide : 7 < d)
    (lt : Slot.peak GateCode.fallback < d)
    (common : (canonical d D a table t p).Fixed (trial C m d)) :
    Compile.Inputs C (program d D a table t C L) R m := by
  let r := canonical d D a table t p
  let s := r.reframe (trial C m d)
  have gt : 3 < d := by omega
  have agreed : ∀ z, s.Agreement (r.rename (Scan.slots z p)) := by
    intro z
    rw [show r.rename (Scan.slots z p) = r from canonicalRename d D a table t z p]
    exact r.fixedAgreement _ common
  let S := readSlot m d p
  have ok {Ξ : List (Formula 2)} : s.S.Good Ξ :=
    Slot.Trial.good C x y p S (AmbientData.FramePack.good m d p)
  let F (Ξ : List (Formula 2)) := r.frame s C (decoder m) L gt (ok (Ξ := Ξ)) rfl agreed
  refine ⟨F _,lt,F _,Slot.Trial.head S wide,Slot.Trial.tail S wide,
    Slot.Trial.atHead C x y p S wide,Slot.Trial.atTail C x y p S wide,?_⟩
  exact r.entryEq s C (decoder m) L gt (Slot.Trial.atHead C x y p S wide) (agreed x)

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
