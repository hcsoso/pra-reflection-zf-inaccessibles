import TimeTravelZF.CertificateSessionCarried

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

def certificateAt {m : Nat} (D : Session) (p labels base aux table t : Term (m+1)) (src : Row (m+1)) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  Formula.imp (D.numerical x table t (.var 0))
    (D.certified p base x table (D.loop x t (.var 0)) src.tape)

def certificates (D : Session) (p labels base aux table t : Term n) (src : Row n) :=
  Formula.all (D.certificateAt (rise p) (rise labels) (rise base) (rise aux)
    (rise table) (rise t) (liftRow src))

def certifyAll (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (bound : Slot.formulaPeak (pairLaw D.k Term.var) < slot.arity)
    (p labels base aux table t : Term n) (src : Row n) :
    Procedure slot Δ (.imp (available D.k (History.header (startInput D.fuel D.k p)) src labels)
      (D.certificates p labels base aux table t src)) := by
  refine .impIntro (.allIntro (.impIntro ?_))
  refine certify (D := D) (base := rise base) (aux := rise aux) (table := rise table)
    (p := rise p) (src := liftRow src) (labels := rise labels)
    (t := rise t) (j := .var 0) room cap bound ?_ (.logical (.premise .zero))
  rw [← liftStart]
  exact .logical (.premise (.succ .zero))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
