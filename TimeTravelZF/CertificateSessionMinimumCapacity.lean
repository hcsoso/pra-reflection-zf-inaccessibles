import TimeTravelZF.CertificateSessionMinimumResume
import TimeTravelZF.CertificateSessionMinimumCapacityRows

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


open Collect.Shared.Reentry.MinimumRows.Size
open Slot.MinimumSize
set_option pp.maxSteps 180

def score : {m : Nat} → Formula m → Nat
  | _, .falsum => 0
  | _, .eq x y => max (cost x) (cost y)
  | _, .conj a b => max (score a) (score b)
  | _, .imp a b => max (score a) (score b)
  | _, .all a => score a
  | _, .ex a => score a

theorem scoreBound (p : Formula n) : Slot.formulaPeak p ≤ score p := by
  induction p with
  | falsum => exact Nat.le_refl _
  | eq x y => exact Nat.max_le.mpr ⟨Nat.le_trans (costBound x) (Nat.le_max_left ..),
      Nat.le_trans (costBound y) (Nat.le_max_right ..)⟩
  | conj _ _ ha hb | imp _ _ ha hb =>
    exact Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left ..),Nat.le_trans hb (Nat.le_max_right ..)⟩
  | all _ h | ex _ h => exact h

theorem costThree (f : Program 3) (x y z : Term n) :
    cost (.ternary f x y z) = max (weight f) (max (cost x) (max (cost y) (cost z))) := by
  rw [Slot.MinimumSize.ternary,weight]
  have := floorCost x
  omega

theorem costOne (f : Program 1) (x : Term n) :
    cost (.unary f x) = max (weight f) (cost x) := by
  rw [Slot.MinimumSize.unary,weight]
  have := floorCost x
  omega

theorem resumeScore (k : Nat) (A B : Aux.F) :
    score (resumeLaw k A Term.var) = score (resumeLaw k B Term.var) := by
  simp only [resumeLaw,score,costThree,weight,codeCost k A B,resumeCost k A B]

def literalLink (A : Aux.F) (t : Term n) :=
  Formula.imp (.eq (.unary (Minimum.Gate.code A) (Frozen.callAddress t)) .one)
    (hit (channels A) (context t) (trees t) (target t))

theorem literalScore (A B : Aux.F) (t : Term n) :
    score (literalLink A t) = score (literalLink B t) := by
  have q : weight (channels A).question = weight (channels B).question :=
    questionCost (n := 1) A B
  have r : weight (channels A).receiver = weight (channels B).receiver := by
    change cost (Minimum.receiver (n := 1) A) = cost (Minimum.receiver (n := 1) B)
    simp only [Minimum.receiver,Exit.neg,TreeScan.push,binary,formCost]
  have p : weight (channels A).parameters = weight (channels B).parameters := by
    change cost (Minimum.parameters (n := 1) A) = cost (Minimum.parameters (n := 1) B)
    simp only [Minimum.parameters,Minimum.rest,Travel.pair,binary,formCost]
  simp only [literalLink, hit, row, score, costOne, TreeScan.push, Travel.mapped, binary,
    gateWeight A B, q, r, p]

def minimumWidth (k : Nat) :=
  (max (rowPeak k) (max (score (resumeLaw k (.roof 0) Term.var))
    (score (literalLink (.roof 0) (.var (n := 1) 0))))).succ

structure UniformRoom (k : Nat) (slot : Slot 2) : Prop where
  rows : ∀ A, Slot.formulaPeak (MinimumRows.law k A Term.var) < slot.arity
  resume : ∀ A, Slot.formulaPeak (resumeLaw k A Term.var) < slot.arity
  link : ∀ A, Slot.formulaPeak (literalLink A (.var (n := 1) 0)) < slot.arity

theorem uniformRoom {k : Nat} (h : minimumWidth k ≤ slot.arity) : UniformRoom k slot := by
  have h' := Nat.lt_of_succ_le h
  have hr := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h'
  have rest := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h'
  constructor
  · intro A
    exact Nat.lt_of_le_of_lt (rowBound k A) hr
  · intro A
    apply Nat.lt_of_le_of_lt (scoreBound _)
    rw [resumeScore k A (.roof 0)]
    exact Nat.lt_of_le_of_lt (Nat.le_max_left ..) rest
  · intro A
    apply Nat.lt_of_le_of_lt (scoreBound _)
    rw [literalScore A (.roof 0)]
    exact Nat.lt_of_le_of_lt (Nat.le_max_right ..) rest

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
