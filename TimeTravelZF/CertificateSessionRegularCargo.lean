import TimeTravelZF.CertificateSessionRegularResetBase
import TimeTravelZF.CertificateSessionCollectionFile
import TimeTravelZF.CertificateSessionRoofCargo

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

def regularCargo (D : Session) (a table t : Term n) :=
  let g := packed D.fuel D.k a
  let dst := Restart.now D.k D.policy g (.unary .succ (.unary .succ (clock t)))
  let labels := snd (papers t)
  Formula.conj (cargoAt (packedCost D.fuel) D.scanner a D.k (History.header g).budget table
    dst.log dst.board labels (fst (localData t)) (fst (papers t)) (snd (snd (localData t))))
    (.eq (Travel.size labels) (Travel.size dst.log))

/-- Both the return and the reset preserve the log. Composing their equations lets
    the original file and page checks move to the reset board in one application. -/
def regularCargoAt (room : SeedRoom D.k slot) (state : Procedure slot Δ (D.waitingState a table t))
    (move : let g := packed D.fuel D.k a
            let i := Term.unary .succ (clock t)
            let v := reg D.k D.policy g
            Procedure slot Δ (D.moved a t (RegularMatch.refreshed D.k g (v i)
              (v (.unary .succ i)) table t))) :
    Procedure slot Δ (D.regularCargo a table t) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let dst := Restart.now D.k D.policy g (.unary .succ (.unary .succ (clock t)))
  have old := collectBefore (D := D) (a := a) (table := table) (t := t) room state.conjLeft.conjLeft
  have reset := move.conjRight.conjRight.conjRight.conjLeft.conjLeft
  have back := state.conjLeft.conjRight.conjLeft.conjRight.conjRight.conjLeft
  have len := Procedure.chainEq gt state.conjRight.conjLeft.conjRight
    (.unary gt Lists.size (.symm gt reset))
  have files := carryFiles (f := packedCost D.fuel) (scanner := D.scanner) (a := a)
    (N := (History.header g).budget)
    (p := (D.row a t).log) (b := (D.row a t).board) (q := dst.log) (tab := table)
    (labels := snd (papers t)) (tape := fst (localData t)) (log := fst (papers t))
    (shelf := snd (snd (localData t))) (w₀ := fst (snd (localData t)))
    (ctx := fst (fst (clauses t))) (vs := snd (fst (clauses t))) (cs := fst (snd (clauses t)))
    room dst.board (.chainEq gt reset back) old
  exact join gt files len

structure RegularCargoRoom (k : Nat) (slot : Slot 2) extends SeedRoom k slot where
  clockRoom : Positive.Room k slot
  carry : Slot.formulaPeak (PairFile.law k Term.var) < slot.arity
  reserve : Slot.formulaPeak (PermitReserve.law k 2 Term.var) < slot.arity

def regularPairCargo (room : RegularCargoRoom D.k slot)
    (state : Procedure slot Δ (D.waitingState a table t))
    (move : let g := packed D.fuel D.k a
            let i := Term.unary .succ (clock t)
            let v := reg D.k D.policy g
            Procedure slot Δ (D.moved a t (RegularMatch.refreshed D.k g (v i)
              (v (.unary .succ i)) table t)))
    (step : let g := packed D.fuel D.k a
            let j := Term.unary .succ (.unary .succ (clock t))
            let v := reg D.k D.policy g
            Procedure slot Δ (IndexedPair.result D.k g (v j) (v (.unary .succ j)) .zero)) :
    let g := packed D.fuel D.k a
    let j := Term.unary .succ (.unary .succ (clock t))
    let dst := Restart.now D.k D.policy g (.unary .succ j)
    Procedure slot Δ (cargoAt (packedCost D.fuel) D.scanner a D.k (History.header g).budget
      table dst.log dst.board (padLabels (snd (papers t)) 2) (padLabels (fst (localData t)) 2)
      (fst (papers t)) (snd (snd (localData t)))) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (.unary .succ (clock t))
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ i)
  let labels := snd (papers t)
  let tape := fst (localData t)
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  let u := Collect.firstPage D.k (History.header g).budget (Generate.decode v)
  let σ : Fin 9 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases table (Fin.cases labels (Fin.cases tape (triple log shelf u))))))
  let τ : Fin 7 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases labels (triple tape table log))))
  have start := regularCargoAt (D := D) (a := a) (table := table) (t := t) room.toSeedRoom state move
  have old := start.conjLeft
  have safe := move.conjRight.conjLeft
  have pos := (Positive.reached (Δ := Δ) room.clockRoom D.policy
    (.unary (packedCost D.fuel) a) a i).impElim move.conjLeft
  have law := PermitReserve.applyAt (S := slot) (k := D.k) (count := 2) (Δ := Δ)
    (PermitReserve.twoProof D.k) room.reserve τ
  have ready := ((law.impElim safe).impElim pos).impElim step.conjLeft
  have rest := ready.impElim (join gt old.conjRight.conjLeft.conjLeft old.conjRight.conjRight)
  have file := old.conjLeft
  have saved := file.conjLeft
  have data := join gt saved.conjLeft (join gt saved.conjRight.conjLeft old.conjRight.conjLeft.conjRight)
  have input := join gt data file.conjRight.conjRight.conjLeft
  have rule := (PairFile.applyAt (Δ := Δ) room.carry σ).impElim safe
  have out := ((rule.impElim step.conjLeft).impElim start.conjRight).impElim input
  have next := out.conjLeft
  have stored := join gt next.conjLeft (join gt next.conjRight.conjLeft saved.conjRight.conjRight)
  have checks := join gt out.conjRight file.conjRight.conjRight.conjRight
  have after := join gt stored (join gt file.conjRight.conjLeft checks)
  exact join gt after (join gt (join gt rest.conjLeft next.conjRight.conjRight) rest.conjRight)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
