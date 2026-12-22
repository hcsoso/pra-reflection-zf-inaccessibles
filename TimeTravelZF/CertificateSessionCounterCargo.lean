import TimeTravelZF.CertificateSessionCounterLast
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
open CommandProof (ReturnRows outputAt)

def counterBook (h : Procedure slot Δ (D.counterRecord a table t)) (gt : 3 < slot.arity) :
    Procedure slot Δ (D.outputBook a (outputAt D .counter a t)) := by
  have old := h.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  exact join gt old.conjLeft.conjRight.conjRight.conjRight.conjLeft old.conjRight.conjLeft

/-- The draw appends one page and the trip preserves that log. Both transport laws
    therefore apply directly from the waiting register to the final register. -/
def counterCargo (room : SeedRoom D.k slot) (clockRoom : Positive.Room D.k slot)
    (bound : Slot.formulaPeak (PermitReserve.law D.k 1 Term.var) < slot.arity)
    (fileBound : Slot.formulaPeak (RoofFile.law D.k Term.var) < slot.arity)
    (h : Procedure slot Δ (D.counterRecord a table t))
    (last : Procedure slot Δ (D.counterFinal a t)) :
    Procedure slot Δ (D.outputCargo a table (outputAt D .counter a t)) := by
  let gt := room.wide
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let s := reg D.k D.policy g (.unary .succ (.unary .succ i))
  let labels := snd (papers t)
  let tape := fst (localData t)
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  let σ : Fin 8 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases table (Fin.cases labels (triple tape log shelf)))))
  let τ : Fin 7 → Term n := Fin.cases g (Fin.cases v (Fin.cases s
    (Fin.cases labels (triple tape table log))))
  have prior := reserveBefore (D := D) (a := a) (table := table) (t := t)
    room clockRoom h.conjLeft.conjLeft
  have page := last.conjRight.conjRight.conjLeft
  have law := PermitReserve.applyAt (S := slot) (k := D.k) (count := 1) (Δ := Δ)
    (PermitReserve.oneProof D.k) bound τ
  have ready := (law.impElim prior.conjLeft).impElim prior.conjRight.conjLeft
  have rest := (ready.impElim page).impElim prior.conjRight.conjRight
  have old := waitCargo (D := D) (a := a) (table := table) (t := t) room h.conjLeft.conjLeft
  have sync := h.conjLeft.conjRight.conjLeft
  have file := old.conjLeft
  have saved := file.conjLeft
  have data := join gt saved.conjLeft (join gt saved.conjRight.conjLeft old.conjRight.conjLeft.conjRight)
  have input := join gt data file.conjRight.conjRight.conjLeft
  have rule := (RoofFile.applyAt (Δ := Δ) fileBound σ).impElim prior.conjLeft
  have out := ((rule.impElim page).impElim sync.conjRight).impElim input
  have next := out.conjLeft
  have stored := join gt next.conjLeft (join gt next.conjRight.conjLeft saved.conjRight.conjRight)
  have checks := join gt out.conjRight file.conjRight.conjRight.conjRight
  have after := join gt stored (join gt file.conjRight.conjLeft checks)
  exact join gt after (join gt (join gt rest.conjLeft next.conjRight.conjRight) rest.conjRight)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
