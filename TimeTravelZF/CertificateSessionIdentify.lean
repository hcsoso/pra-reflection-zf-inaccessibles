import TimeTravelZF.CertificateSessionSelect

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


def identified (D : Session) (p base a table t prev : Term n) :=
  let cfg := History.header (startInput D.fuel D.k p)
  Formula.conj (D.observed p base a table t prev) (D.selected cfg.budget a table t)

def identify (room : LoadRoom D.k slot)
    (bound : Slot.formulaPeak (pairLaw D.k Term.var) < slot.arity)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (num : Procedure slot Δ (D.numerical (Restart.payload p src labels (Travel.pair base aux)) table t j)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    Procedure slot Δ (D.identified p base x table (D.loop x t j) src.tape) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  have result := observe (D := D) (base := base) (aux := aux) (table := table) (t := t)
    (j := j) room ready num
  exact join room.wide result
    (selectPair (D := D) (N := (History.header (startInput D.fuel D.k p)).budget)
      (p := p) (table := table) (t := D.loop x t j) (a := x)
      bound num.conjLeft result.conjLeft.conjRight.conjRight.conjRight)

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
