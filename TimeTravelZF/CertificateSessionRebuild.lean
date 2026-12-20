import TimeTravelZF.CertificateSessionMeasureRow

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


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
variable {p labels extra : Term n} {src : Row n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.Symbolic (journal)
variable {base aux : Term n}


def restored (D : Session) (p base t : Term n) :=
  let g := fst (papers t)
  Formula.conj (journal D.fuel D.scanner p g)
    (.conj (Frozen.filteredAt base g) (oldSites D.site g))

def restoreLog (room : SeedRoom D.k slot)
    (h : Procedure slot Δ (D.active (Restart.payload p src labels (Travel.pair base aux)) table t)) :
    Procedure slot Δ (D.restored p base t) := by
  have records := h.conjLeft.conjLeft.conjLeft
  have kept := Entries.Variable.restore (p := p) (g := fst (papers t))
    (fuel := D.fuel) (scanner := D.scanner) room src labels base aux records.conjRight.conjLeft
  exact join room.wide kept.conjLeft (join room.wide kept.conjRight
    records.conjLeft.conjRight.conjRight.conjRight.conjLeft)

def row (D : Session) (a t : Term n) :=
  Restart.now D.k D.policy (packed D.fuel D.k a) (clock t)

def snapshot (D : Session) (N p a table t : Term n) :=
  let dst := D.row a t
  rows D.fuel D.scanner D.k (Frozen.rowArgs N dst.log dst.board p table
    (snd (papers t)) (fst (localData t)) (fst (papers t)) (snd (snd (localData t)))
    (fst (snd (localData t))) (fst (fst (clauses t))) (snd (fst (clauses t)))
    (fst (snd (clauses t))))

def rebuild (gt : 3 < slot.arity)
    (h : Procedure slot Δ (D.active a table t))
    (source : Procedure slot Δ (journal D.fuel D.scanner p (fst (papers t)))) :
    Procedure slot Δ (D.snapshot (History.header (packed D.fuel D.k a)).budget p a table t) := by
  have records := h.conjLeft.conjLeft.conjLeft
  have order := records.conjLeft.conjRight.conjRight
  have book := h.conjLeft.conjLeft.conjRight.conjRight
  have deep := book.conjRight.conjRight
  have guards := h.conjLeft.conjRight
  have funds := guards.conjRight
  have bank := funds.conjRight
  have sealedRows := bank.conjRight
  have tape := sealedRows.conjRight
  have cells := tape.conjRight
  have scan := cells.conjRight
  have store := join gt records.conjRight.conjRight (join gt book.conjLeft deep.conjLeft)
  have file := join gt store (join gt source (join gt scan.conjLeft guards.conjLeft))
  have checked := join gt order.conjRight.conjRight h.conjRight.conjLeft
  have reserve := join gt funds.conjLeft (join gt bank.conjLeft sealedRows.conjLeft)
  have pages := join gt order.conjLeft (join gt reserve (join gt tape.conjLeft cells.conjLeft))
  have items := join gt h.conjLeft.conjLeft.conjRight.conjLeft
    (join gt book.conjRight.conjLeft (join gt deep.conjRight scan.conjRight))
  exact join gt (join gt file (join gt checked pages)) items

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
