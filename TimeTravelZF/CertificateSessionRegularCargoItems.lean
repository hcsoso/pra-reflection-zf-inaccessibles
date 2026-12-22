import TimeTravelZF.CertificateSessionRegularCargo
import TimeTravelZF.CertificateSessionPairTree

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

/-- The reset and the following pair use the same two dependencies. -/
def regularDependencies (D : Session) (a t : Term n)
    (P : Term n → Term n → Term n → Formula n) :=
  let g := packed D.fuel D.k a
  let z := Collect.Shared.keyAt t
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate D.k g (branchArgument t) (branchProofs t) (branchFormula t)
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees (snd (snd (localData t))) z) .zero
  let m := Service.Regular.Refill.payload D.k g (branchArgument t) (branchProofs t) (branchFormula t)
  let w := Seal.Regular.frame X y
  let xs := Seal.Regular.stash d m
  let cs := Service.Regular.Refill.pairTrees X y d c m
  P w xs cs

def regularVaultRows (D : Session) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (.unary .succ (clock t))
  let dst := Restart.now D.k D.policy g j
  D.regularDependencies a t fun w xs cs ↦
    Cross.Vault.checked D.k (snd (papers t)) (fst (localData t))
      (boardView D.k dst.log dst.board) w Seal.Regular.depsCtx xs cs

def regularTrees (D : Session) (a table t i : Term n) (count : Nat) :=
  let g := packed D.fuel D.k a
  let dst := Restart.now D.k D.policy g i
  D.regularDependencies a t fun w xs cs ↦
    seedRows D.k (History.header g).budget table dst.log dst.board (fst (papers t))
      (padLabels (snd (papers t)) count) (padLabels (fst (localData t)) count)
      w Seal.Regular.depsCtx xs cs

def regularResetItems (gt : 3 < slot.arity)
    (move : let g := packed D.fuel D.k a
            let i := Term.unary .succ (clock t)
            let v := reg D.k D.policy g
            Procedure slot Δ (D.moved a t (RegularMatch.refreshed D.k g (v i)
              (v (.unary .succ i)) table t)))
    (vault : Procedure slot Δ (D.regularVaultRows a t)) :
    Procedure slot Δ (D.regularTrees a table t (.unary .succ (.unary .succ (clock t))) 0) := by
  have prepared := move.conjRight.conjRight.conjRight.conjRight.conjRight.conjRight
  exact join gt prepared.conjLeft (join gt prepared.conjRight.conjLeft
    (join gt prepared.conjRight.conjRight vault))

def regularPairItems (room : RegularCargoRoom D.k slot)
    (bound : Slot.formulaPeak (PairTree.law D.k Term.var) < slot.arity)
    (state : Procedure slot Δ (D.waitingState a table t))
    (move : let g := packed D.fuel D.k a
            let i := Term.unary .succ (clock t)
            let v := reg D.k D.policy g
            Procedure slot Δ (D.moved a t (RegularMatch.refreshed D.k g (v i)
              (v (.unary .succ i)) table t)))
    (step : let g := packed D.fuel D.k a
            let j := Term.unary .succ (.unary .succ (clock t))
            let v := reg D.k D.policy g
            Procedure slot Δ (IndexedPair.result D.k g (v j) (v (.unary .succ j)) .zero))
    (vault : Procedure slot Δ (D.regularVaultRows a t)) :
    let j := Term.unary .succ (.unary .succ (clock t))
    Procedure slot Δ (D.regularTrees a table t (.unary .succ j) 2) := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (.unary .succ (clock t))
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let z := Collect.Shared.keyAt t
  let X := Seal.Regular.Gate.firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate D.k g (branchArgument t) (branchProofs t) (branchFormula t)
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees (snd (snd (localData t))) z) .zero
  let m := Service.Regular.Refill.payload D.k g (branchArgument t) (branchProofs t) (branchFormula t)
  let w := Seal.Regular.frame X y
  let xs := Seal.Regular.stash d m
  let cs := Service.Regular.Refill.pairTrees X y d c m
  let labels := snd (papers t)
  let tape := fst (localData t)
  let log := fst (papers t)
  let σ : Fin 11 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases labels (Fin.cases tape (Fin.cases table (Fin.cases log
      (Fin.cases w (triple Seal.Regular.depsCtx xs cs))))))))
  have gt := room.wide
  have prior := regularCargoAt (D := D) (a := a) (table := table) (t := t) room.toSeedRoom state move
  have tree := regularResetItems (D := D) (a := a) (table := table) (t := t) gt move vault
  have pos := (Positive.reached (Δ := Δ) room.clockRoom D.policy
    (.unary (packedCost D.fuel) a) a i).impElim move.conjLeft
  exact (PairTree.applyAt (Δ := Δ) bound σ).impElim
    (join gt step.conjLeft (join gt step.conjRight.conjLeft (join gt move.conjRight.conjLeft.conjRight
      (join gt pos (join gt prior.conjRight tree)))))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
