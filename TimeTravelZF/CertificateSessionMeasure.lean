import TimeTravelZF.CertificateSessionDistance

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

def destination (D : Session) (a t : Term n) :=
  tapeAt D.k D.policy (packed D.fuel D.k a) (clock t)

def distance (D : Session) (a t prev : Term n) :=
  History.extendsBy prev (D.destination a t) (clock t)

def measure (room : LoadRoom D.k slot)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (state₀ : Procedure slot Δ (D.active (Restart.payload p src labels extra) table t)) :
    Procedure slot Δ (D.distance (Restart.payload p src labels extra) t src.tape) := by
  let x := Restart.payload p src labels extra
  let g := packed D.fuel D.k x
  let start := tapeAt D.k D.policy g .zero
  have r := (boot room D.fuel D.policy extra ready).conjLeft
  iterate 10 replace r := Procedure.conjRight r
  have eq : Procedure slot Δ (.eq start src.tape) := r
  have pass : Procedure slot Δ (Inputs.passes (checks D.k D.policy) (clock t) g) :=
    state₀.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft
  have d := (Distance.inductionSpan room.toRoom D.policy
    (.unary (packedCost D.fuel) x) x (clock t) (Δ := Δ)).impElim pass
  exact join room.wide (.chainEq room.wide d.conjLeft eq)
    (.chainEq room.wide d.conjRight (.binary room.wide .add
      (.unary room.wide Lists.size eq) (.small room.wide (.refl _))))

def departureDistance (room : LoadRoom D.k slot)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (num : Procedure slot Δ (D.numerical (Restart.payload p src labels extra) table t j)) :
    let x := Restart.payload p src labels extra
    Procedure slot Δ (D.distance x (D.loop x t j) src.tape) :=
  measure (D := D) (extra := extra) (table := table) room ready num.conjLeft

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
