import TimeTravelZF.CertificateSessionMinimumCapacityGate
import TimeTravelZF.CertificateSessionMinimumFuelSemantic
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
set_option maxHeartbeats 180000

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


open Aux Aux.Replay.Numeric Stopping
open AddressCode (ctxCode)
open Pattern (eval)
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger



open Slot.MinimumSize
open Collect.Shared.Reentry.MinimumRows.Size
open Legacy (liftTest)
open Render (Context)
set_option pp.maxSteps 80

theorem unaryCost (x : Term 1) :
    cost (Term.unary (n := 2) (Test.term x) .zero) = cost x := by
  rw [Slot.MinimumSize.unary,zeroCost,Nat.max_comm]
  rfl

theorem selectionCost (A B : Aux.F) : weight (selector (channels A)) = weight (selector (channels B)) := by
  simp only [selector,schema,MinimumBody.hit,MinimumBody.row,andWeight,eqWeight,channels,TreeScan.push,Travel.mapped,
    Slot.MinimumSize.binary,unaryCost,questionCost (n := 1) A B,Minimum.receiver,
    Minimum.parameters,Minimum.rest,Exit.neg,Travel.pair,formCost]

theorem applyCost {f g : Program 2} (h : weight f = weight g) (x y : Program n) :
    weight (f.apply₂ x y) = weight (g.apply₂ x y) := by
  unfold weight at *
  change max 12 (max 2 (max (Slot.peak f) (max (Slot.peak x) (max (Slot.peak y) 0)))) =
    max 12 (max 2 (max (Slot.peak g) (max (Slot.peak x) (max (Slot.peak y) 0))))
  omega

theorem virtualCost (A B : Aux.F) :
    weight (source D A).check = weight (source D B).check :=
  applyCost (applyCost (selectionCost A B) _ _) _ _

theorem physicalCost (A B : Aux.F) :
    weight (source D A).physical = weight (source D B).physical :=
  applyCost (selectionCost A B) _ _

def priceWidth (k : Nat) :=
  let A := Aux.F.roof 0
  max (fuelWidth k) (max (max (weight (Minimum.Gate.code A))
    (weight (Service.Least.Output.program k A)))
    (max (weight (liftTest (virtual (channels A)))) (weight (physical (channels A))))).succ

theorem eqLt {a b c : Nat} (e : a = b) (h : b < c) : a < c := e.symm ▸ h

theorem priceRoom {d : Nat} (h : priceWidth D.k ≤ d) (A : Aux.F) : Context.PriceRoom d D A := by
  have wide := Nat.le_trans (Nat.le_max_left ..) h
  have rest := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_right ..) h)
  have a := Nat.lt_of_le_of_lt (Nat.le_max_left ..) rest
  have b := Nat.lt_of_le_of_lt (Nat.le_max_right ..) rest
  have g := Nat.lt_of_le_of_lt (Nat.le_max_left ..) a
  have r := Nat.lt_of_le_of_lt (Nat.le_max_right ..) a
  have c := Nat.lt_of_le_of_lt (Nat.le_max_left ..) b
  have p := Nat.lt_of_le_of_lt (Nat.le_max_right ..) b
  refine ⟨?_,?_,?_,wide,?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_max_right ..) (eqLt (gateWeight A (.roof 0)) g)
  · exact Nat.lt_of_le_of_lt (Nat.le_max_right ..) (eqLt (virtualCost (D := D) A (.roof 0)) c)
  · exact Nat.lt_of_le_of_lt (Nat.le_max_right ..) (eqLt (physicalCost (D := D) A (.roof 0)) p)
  · exact Nat.lt_of_le_of_lt (Nat.le_max_right ..) (eqLt (codeCost D.k A (.roof 0)) r)

end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
