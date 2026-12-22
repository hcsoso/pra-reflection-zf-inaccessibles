import TimeTravelZF.CertificateSessionMinimumFuelCodes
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


structure PriceRoom (d : Nat) (D : Session) (A : Aux.F) : Prop where
  gate : Slot.peak (source D A).gate < d
  check : Slot.peak (source D A).check < d
  physical : Slot.peak (source D A).physical < d
  fuel : fuelWidth D.k ≤ d
  resume : Slot.peak (source D A).resume < d

variable {C : Codes} {v d : Nat} {A : Aux.F} {f : Program 1}

theorem pricedHypotheses (h : C.AtPrice D v f) (fits : PriceRoom S.arity D A)
    (e : eval (two (formulaCode A) v) (S.code D.fuel) = Arithmetic.Certificate.program f) :
    sat (two (formulaCode A) v) (hypotheses C S (source D A)) := by
  have g : Search.compiles (Search.legacy C.gate).test Minimum.Gate.code v [A] := fun B _ => h.gate B
  refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_
  · intro B h
    cases h
  · exact compiledAt (h.resume [A]) fits.resume
  · exact (Search.safeCompiles (h.next [A]) A (by simp)).trans
      (fuelRender D S _ A f fits.fuel e).symm
  · exact compiledAt (h.physical [A]) fits.physical
  · exact compiledAt (h.check [A]) fits.check
  · exact compiledAt g fits.gate

theorem priced (h : C.Fueled D) (fits : PriceRoom d D A)
    (wide : 3 < d) (a table t : Term m) (L : HistoryInduction.Language)
    (e : (Codes.seed m).eval (Descend.single v) = Arithmetic.Certificate.program f)
    (u : eval (two (formulaCode A) v) ((readSlot m d p).code D.fuel) =
      Arithmetic.Certificate.program f) :
    eval (two (formulaCode A) v)
      ((readSlot m d p).form ((decoder m).slots p) (witness D a table t (source D A))) =
    eval (two (formulaCode A) v)
      ((program d D a table t (C.seeded m) L).witness (.var 0) p) :=
  semantic _ _ d wide D a table t L _ (pricedHypotheses (Codes.seededAt h e) fits u)

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
