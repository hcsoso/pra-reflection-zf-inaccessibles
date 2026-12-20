import TimeTravelZF.CertificateSessionTags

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
set_option maxHeartbeats 380000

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

def localState (k : Nat) (labels r : Term n) :=
  Formula.conj (.conj (Travel.slot labels Launch.BankSeed.two Ledger.bank) (BankOnly.holds labels))
    (BankTrace.RowAnchor.atBoard k labels (Generate.decode r))

open BankTrace
def updateLaw (k : Nat) (x r z s l y u : Term n) :=
  Formula.imp (.eq s (.ternary (Batch.Mixed.machine k) x r z))
    (.imp (Batch.Mixed.guard k x r z)
      (.imp (.eq u (RowAnchor.updated l r s z y))
        (.imp (localState k l r) (localState k u s))))

def updateProof (k : Nat) (x r z s l y u : Term n) : Proof [] (updateLaw k x r z s l y u) := by
  let Γ := [localState k l r, Formula.eq u (RowAnchor.updated l r s z y),
    Batch.Mixed.guard k x r z, Formula.eq s (.ternary (Batch.Mixed.machine k) x r z)]
  have e : Proof Γ (.eq s (.ternary (Batch.Mixed.machine k) x r z)) :=
    .logical (.premise (.succ (.succ (.succ .zero))))
  have out := e.eqTrans (Batch.Mixed.machineEq _ _ _ _)
  have ok : Proof Γ (Batch.Mixed.guard k x r z) := .logical (.premise (.succ (.succ .zero)))
  have eq : Proof Γ (.eq u (RowAnchor.updated l r s z y)) := .logical (.premise (.succ .zero))
  have h : Proof Γ (localState k l r) := .logical (.premise .zero)
  have src := Proof.conjRight h
  have hit := Proof.conjLeft (Proof.conjLeft h)
  have len := Proof.conjLeft (Proof.conjRight (Proof.conjRight src))
  have next := RowAnchor.advanceWord y out ok (.conjIntro len.symmEq hit) src
  refine .impIntro (.impIntro (.impIntro (.impIntro
    (.conjIntro (.conjIntro ?_ ?_) (RowAnchor.changeLabels eq next)))))
  · exact replaceSlot eq (eitherSlot _
      (eitherSlot _ (eitherSlot _ hit (eitherSlot _ (padKeep 1 hit) (padKeep 2 hit))) (rows _ hit))
      (eitherSlot _ (padKeep 2 (Travel.Birth.keep _ hit)) (padding _ hit)))
  · refine BankOnly.build (fun t => ?_)
    have old := BankOnly.read (.conjRight (.conjLeft h)) t
    exact BankTrace.relocate eq (selectUnique _
      (selectUnique _ (selectUnique _ old (selectUnique _ (padUnique 1 old) (padUnique 2 old)))
        (rowUnique _ old))
      (selectUnique _ (padUnique 2 (safeUnique _ old)) (blankUnique _ old)))

end TagRun
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
