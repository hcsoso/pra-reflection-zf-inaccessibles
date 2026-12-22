import TimeTravelZF.CertificateSessionRegularWriteLaw
import TimeTravelZF.CertificateSessionRegularCargoItems
import TimeTravelZF.CertificateSessionRegularVault
import TimeTravelZF.CertificateSessionGraphLast
import TimeTravelZF.CertificateSessionCounterReserve
import TimeTravelZF.CertificateSessionServiceWrite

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
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming sites → oldSites
variable {raw admission : Program 1}

structure RegularWriteRoom (k : Nat) (slot : Slot 2) extends RegularCargoRoom k slot where
  vaultRoom : RegularVaultRoom k slot
  trees : Slot.formulaPeak (PairTree.law k Term.var) < slot.arity
  write : Slot.formulaPeak (RegularWrite.law k Term.var) < slot.arity

def regularWritten (D : Session) (a table t : Term n) :=
  let g := packed D.fuel D.k a
  let N := (History.header g).budget
  let i := Term.unary .succ (.unary .succ (clock t))
  let src := Restart.now D.k D.policy g i
  let dst := Restart.now D.k D.policy g (.unary .succ i)
  D.regularDependencies a t fun w xs cs ↦
    let next := Cutting.extended D.k N .zero Seal.Regular.question .zero (fst (papers t))
      w xs Seal.Regular.depsCtx src
    Formula.conj (.conj (oldSites D.site next) (Entries.Variable.checked D.fuel D.scanner a next))
      (cargoAt (packedCost D.fuel) D.scanner a D.k N table dst.log dst.board
        (padLabels (snd (papers t)) 2) (padLabels (fst (localData t)) 2)
        next (Travel.snoc (snd (snd (localData t))) cs))

def regularWrite (room : RegularWriteRoom D.k slot)
    (gate : D.site = Mode.Screen.site D.k raw admission)
    (state : Procedure slot Δ (D.waitingState a table t))
    (matched : let g := packed D.fuel D.k a
               let i := Term.unary .succ (clock t)
               Procedure slot Δ (RegularMatch.result D.k g (reg D.k D.policy g i) t))
    (move : let g := packed D.fuel D.k a
            let i := Term.unary .succ (clock t)
            let v := reg D.k D.policy g
            Procedure slot Δ (D.moved a t (RegularMatch.refreshed D.k g (v i)
              (v (.unary .succ i)) table t)))
    (final : Procedure slot Δ (D.graphFinal a t)) :
    Procedure slot Δ (D.regularWritten a table t) := by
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
  let shelf := snd (snd (localData t))
  let next := Cutting.extended D.k (History.header g).budget .zero Seal.Regular.question .zero log
    w xs Seal.Regular.depsCtx (Generate.decode v)
  let σ : Fin 13 → Term n := Fin.cases g (Fin.cases v (Fin.cases s (Fin.cases labels
    (Fin.cases tape (Fin.cases table (Fin.cases log (Fin.cases shelf
      (Fin.cases X (Fin.cases y (triple d m cs))))))))))
  have gt := room.wide
  have step := final.conjRight.conjRight.conjRight
  have vault := regularVault room.vaultRoom state matched move
  have first := regularCargoAt room.toSeedRoom state move
  have start := first.conjLeft
  have last := regularPairCargo room.toRegularCargoRoom state move step
  have before := regularResetItems (D := D) (a := a) (table := table) (t := t) gt move vault
  have after := regularPairItems room.toRegularCargoRoom room.trees state move step vault
  have pos := (Positive.reached (Δ := Δ) room.clockRoom D.policy
    (.unary (packedCost D.fuel) a) a i).impElim move.conjLeft
  have cand := move.conjRight.conjRight.conjRight.conjRight.conjRight.conjLeft.conjLeft
  have rule := ((RegularWrite.applyAt (Δ := Δ) room.write σ).impElim move.conjRight.conjLeft).impElim pos
  have ready := ((rule.impElim step.conjLeft).impElim (counterBudget gt D a)).impElim cand
  have startData := join gt start.conjLeft.conjLeft.conjLeft
    (join gt start.conjLeft.conjLeft.conjRight.conjLeft start.conjRight.conjLeft.conjRight)
  have startFiles := join gt startData (join gt start.conjRight.conjLeft.conjLeft
    (join gt start.conjLeft.conjRight.conjRight.conjLeft (join gt start.conjRight.conjRight before)))
  have lastData := join gt last.conjLeft.conjLeft.conjLeft
    (join gt last.conjLeft.conjLeft.conjRight.conjLeft last.conjRight.conjLeft.conjRight)
  have lastFiles := join gt lastData (join gt last.conjRight.conjLeft.conjLeft
    (join gt last.conjLeft.conjRight.conjRight.conjLeft (join gt last.conjRight.conjRight after)))
  have store := (ready.impElim startFiles).impElim lastFiles
  have out := (store.impElim start.conjLeft.conjLeft.conjRight.conjRight).impElim
    start.conjLeft.conjRight.conjRight.conjRight
  have past := state.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have sites : Procedure slot Δ (oldSites D.site log) := past.conjLeft.conjRight.conjRight.conjRight.conjLeft
  rw [gate] at sites
  have record := Entries.Variable.insertService room.toSeedRoom a log _ _ past.conjRight.conjLeft sites out.conjLeft
  have added : Procedure slot Δ (oldSites D.site next) := by
    rw [gate]
    exact record.conjRight
  have source := (Entries.Variable.separate room.toSeedRoom record.conjLeft).conjLeft
  have data := out.conjRight.conjLeft
  have rest := out.conjRight.conjRight
  have saved := join gt data.conjLeft (join gt data.conjRight.conjLeft rest.conjLeft)
  have book := join gt saved (join gt source (join gt rest.conjRight.conjLeft rest.conjRight.conjRight.conjLeft))
  have tail := rest.conjRight.conjRight.conjRight
  exact join gt (join gt added record.conjLeft)
    (join gt book (join gt (join gt tail.conjLeft data.conjRight.conjRight) tail.conjRight))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
