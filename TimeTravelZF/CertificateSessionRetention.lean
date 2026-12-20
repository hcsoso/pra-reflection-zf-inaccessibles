import TimeTravelZF.CertificateSessionTagRun

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 900000

namespace TagRun
open Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open TreeScan.Travel.Agreement.ProofTree.Depth
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → taggedPolicy, saved → taggedSaved, run → taggedRun
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels renaming stepCode → labelStep, next → taggedNext, labelAt → tagAt
variable {init : Program 1} {emit decide : Program 3} {x y l u : Term n}

open BankTrace


def moveAnchor (gt : 3 < slot.arity) {p b p' b' l' : Term n}
    (el : Procedure slot Δ (.eq l l')) (ep : Procedure slot Δ (.eq p p'))
    (eb : Procedure slot Δ (.eq b b')) (h : Procedure slot Δ (anchor k l p b)) :
    Procedure slot Δ (anchor k l' p' b') := by
  let σ := triple l p b
  let τ := triple l' p' b'
  let A := anchor k (.var (n := 3) 0) (.var 1) (.var 2)
  have e (i : Fin 3) : Procedure slot Δ (.eq (σ i) (τ i)) := by
    cases i using Fin.cases with
    | zero => exact el
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ep
      | succ i =>
        cases i using Fin.cases with
        | zero => exact eb
        | succ i => exact Fin.elim0 i
  have old : Procedure slot Δ (A.subst σ) := by
    unfold A
    rw [anchorSub]
    exact h
  have new := Procedure.transport A gt e old
  unfold A at new
  rw [anchorSub] at new
  exact new

def beginTags (gt : 3 < slot.arity) {cfg : Header n} {src : Row n}
    (h : Procedure slot Δ (installed k (taggedPolicy k init emit decide) g src l))
    (seed : Procedure slot Δ (available k cfg src l)) :
    Procedure slot Δ (atIndex k init emit decide g .zero) := by
  have old := seed.conjRight.conjRight.conjRight.conjRight.conjRight
  have initEq : ArithmeticRow Δ (.eq (tagTape k init emit decide g .zero)
      (initial k (taggedPolicy k init emit decide) g)) :=
    ⟨startTape k init emit decide g,fun _ _ => trivial⟩
  have label := Procedure.chainEq gt (.small gt initEq) h.conjRight
  exact moveAnchor (k := k) gt (.symm gt label) (.symm gt h.conjLeft.conjLeft)
    (.symm gt h.conjLeft.conjRight.conjLeft) old

structure Fits (k : Nat) (slot : Slot 2) : Prop extends Geometry.Fits k slot where
  labels : Slot.formulaPeak (schema k) < slot.arity

def retain (room : Fits k slot) {cfg : Header n} {src : Row n} {labels : Term n}
    (setup : Procedure slot Δ (installed k (taggedPolicy k init emit decide) (Launch.root k c a) src labels))
    (seed : Procedure slot Δ (available k cfg src labels))
    (tests : Procedure slot Δ (Inputs.passes (checks k (taggedPolicy k init emit decide))
      idx (Launch.root k c a)))
    (same : Procedure slot Δ (.eq (tagTape k init emit decide (Launch.root k c a) idx) l)) :
    let dst := Restart.now k (taggedPolicy k init emit decide) (Launch.root k c a) idx
    Procedure slot Δ (physical k dst.log dst.board l) := by
  let g := Launch.root k c a
  let pol := taggedPolicy k init emit decide
  let dst := Restart.now k pol g idx
  have first := beginTags (init := init) (emit := emit) (decide := decide) (g := g) room.wide setup seed
  have tag := ((inductionTags (Δ := Δ) room.wide room.labels init emit decide g idx).impElim first).impElim tests
  have geo := (Geometry.inductionGeometry (Δ := Δ) room.toFits pol c a idx).impElim tests
  have result := moveAnchor (k := k) room.wide same (.small room.wide (.refl dst.log))
    (.small room.wide (.refl dst.board)) tag
  exact join room.wide geo.conjLeft (join room.wide geo.conjRight.conjLeft
    (join room.wide geo.conjRight.conjRight.conjLeft
      (join room.wide geo.conjRight.conjRight.conjRight result)))

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
