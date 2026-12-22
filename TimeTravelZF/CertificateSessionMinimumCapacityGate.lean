import TimeTravelZF.CertificateSessionMinimumCapacityBase
import TimeTravelZF.CertificateSessionMinimumCapacityCost

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows.Size
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Annotation (counter)
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Slot.MinimumSize

def weight (p : Program n) := max 12 (Slot.peak p)

private theorem spread (x y : Nat) :
    max 12 (max x y) = max (max 12 x) (max 12 y) := by omega

theorem ifLtWeight (x y a b : Program n) :
    weight (ifLt x y a b) = max (max (weight x) (weight y)) (max (weight a) (weight b)) := by
  unfold weight
  change max 12 (max 3 (max (Slot.peak ifZero) (max (max 2 (max (Slot.peak sub)
    (max (Slot.peak y) (max (Slot.peak x) 0)))) (max (Slot.peak b) (max (Slot.peak a) 0))))) = _
  have hi : Slot.peak ifZero ≤ 12 := by decide
  have hs : Slot.peak sub ≤ 12 := by decide
  have prune (x : Nat) : max 12 (max 12 x) = max 12 x := by omega
  simp only [prune,spread,Nat.max_eq_left hi,Nat.max_eq_left hs]
  have aux (u v r s : Nat) (a : 12 ≤ u) (b : 12 ≤ v) (c : 12 ≤ r) (d : 12 ≤ s) :
      max 12 (max (max 12 (max v (max u 12))) (max s (max r 12))) =
        max (max u v) (max r s) := by
    rw [Nat.max_eq_left a, Nat.max_eq_left c, Nat.max_comm v u, Nat.max_comm s r]
    omega
  exact aux (weight x) (weight y) (weight a) (weight b) (Nat.le_max_left ..) (Nat.le_max_left ..) (Nat.le_max_left ..) (Nat.le_max_left ..)

theorem eqWeight (x y : Term n) :
    weight (Test.code (.eq x y)) = max (cost x) (cost y) := by
  simp only [Test.code,equalP,ifLtWeight]
  have z : weight (constNat n 0) = 12 := rfl
  have o : weight (constNat n 1) = 12 := rfl
  rw [z,o]
  unfold weight cost
  omega

theorem andWeight (x y : Formula n) :
    weight (Test.code (.conj x y)) = max (weight (Test.code x)) (weight (Test.code y)) := by
  simp only [Test.code,andP,ifOne,ifLtWeight]
  have z : weight (constNat n 0) = 12 := rfl
  have o : weight (constNat n 1) = 12 := rfl
  have t : weight (constNat n 2) = 12 := rfl
  rw [z,o,t]
  unfold weight
  omega

theorem questionCost (A B : Aux.F) :
    cost (Minimum.question (n := n) A) = cost (Minimum.question (n := n) B) := by
  simp only [Minimum.question,tagTerm,binary,formCost]


theorem gateWeight (A B : Aux.F) : weight (Minimum.Gate.code A) = weight (Minimum.Gate.code B) := by
  have e : weight (Test.code (Minimum.Gate.schema A)) = weight (Test.code (Minimum.Gate.schema B)) := by
    simp only [Minimum.Gate.schema, Minimum.Gate.matchesRow, andWeight, eqWeight,
      questionCost (n := 3) A B, contextCost A B]
  unfold weight at *
  rw [Minimum.Gate.code,Minimum.Gate.code,Slot.peak,Slot.peak]
  omega

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows.Size
