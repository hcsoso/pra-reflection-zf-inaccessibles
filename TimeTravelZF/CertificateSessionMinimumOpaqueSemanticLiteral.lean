import TimeTravelZF.CertificateSessionMinimumOpaqueSemantic
import TimeTravelZF.CertificateSessionMinimumOpaqueOutputs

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


open Aux Aux.Replay.Numeric Stopping
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger

structure Small (d : Nat) (e : Head) : Prop where
  gate : Slot.peak e.gate < d
  check : Slot.peak e.check < d
  physical : Slot.peak e.physical < d
  next : Slot.peak e.next < d
  resume : Slot.peak e.resume < d

theorem literalSymbol (ρ : Fin 2 → Nat) {f : Program j} (h : Slot.peak f < S.arity) :
    Arithmetic.Certificate.program f = eval ρ (S.code f) := by
  have e : eval ρ (.numeral (Arithmetic.Certificate.program f)) = eval ρ (S.code f) :=
    sound (S.unaffected (Δ := []) f h) ρ (by intro B b; cases b)
  exact (Pattern.numeralEval _ _).symm.trans e

theorem compiledAt {f : Aux.F → Program j} {u : Program 2} {v : Nat} {A : Aux.F}
    (c : Search.compiles u f v [A]) (h : Slot.peak (f A) < S.arity) :
    holds (two (formulaCode A) v) (.eq (.binary (Search.safe j u) (.var 0) p) (S.code (f A))) := by
  have t := Search.safeCompiles c A (by simp)
  exact t.trans (literalSymbol _ h)

theorem literalHypotheses {C : Codes} {D : Session} (e : C.Exact D)
    (S : Slot 2) (A : Aux.F) (v : Nat) (fits : Small S.arity (source D A)) :
    sat (two (formulaCode A) v) (hypotheses C S (source D A)) := by
  obtain ⟨a,b,c,d⟩ := e.2 v [A]
  have g : Search.compiles (Search.legacy C.gate).test Minimum.Gate.code v [A] := fun B _ => e.1 B
  refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_
  · intro B h
    cases h
  · exact compiledAt d fits.resume
  · exact compiledAt c fits.next
  · exact compiledAt b fits.physical
  · exact compiledAt a fits.check
  · exact compiledAt g fits.gate

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
