import TimeTravelZF.CertificateSessionIdentifyRow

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

open Inaccessible.Deduction.Permanent
theorem headerUp (f : Program 1) (k : Nat) (p : Term n) :
    liftHeader (History.header (startInput f k p)) = History.header (startInput f k (rise p)) := by
  have g : rise (startInput f k p) = startInput f k (rise p) := by
    unfold startInput
    rw [Restart.Cutoff.rootRise]
    simp only [rise,Term.rename_unary]
  rw [← g]
  simp only [liftHeader,History.header,History.dots0,History.graph0,History.marks0,
    History.fuel0,History.pin0,History.origin,chargedBody,Deduction.Target.body,Deduction.Target.pair,
    fst,snd,Travel.pair,rise,Term.rename_binary,Term.rename_unary]

theorem liftStart (f : Program 1) (k : Nat) (p labels : Term n) (src : Row n) :
    (Restart.available k (History.header (startInput f k p)) src labels).weaken =
    Restart.available k (History.header (startInput f k (rise p))) (liftRow src) (rise labels) := by
  unfold Restart.available
  refine congr (congrArg Formula.conj ?_) ?_
  · exact (liftReady k _ src).trans (by rw [headerUp])
  · simp only [liftRow]
    lift_formulas TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.physical TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.BankOnly.holds rise

def reportAt {m : Nat} (D : Session) (p labels base aux table t : Term (m+1)) (src : Row (m+1)) :=
  let x := Restart.payload p src labels (Travel.pair base aux)
  Formula.imp (D.numerical x table t (.var 0))
    (D.identified p base x table (D.loop x t (.var 0)) src.tape)

def reports (D : Session) (p labels base aux table t : Term n) (src : Row n) :=
  Formula.all (D.reportAt (rise p) (rise labels) (rise base) (rise aux)
    (rise table) (rise t) (liftRow src))

def identifyAll (room : LoadRoom D.k slot)
    (bound : Slot.formulaPeak (pairLaw D.k Term.var) < slot.arity)
    (p labels base aux table t : Term n) (src : Row n) :
    Procedure slot Δ (.imp (available D.k (History.header (startInput D.fuel D.k p)) src labels)
      (D.reports p labels base aux table t src)) := by
  refine .impIntro (.allIntro (.impIntro ?_))
  refine identify (D := D) (base := rise base) (aux := rise aux) (table := rise table)
    (p := rise p) (src := liftRow src) (labels := rise labels)
    (t := rise t) (j := .var 0) room bound ?_ (.logical (.premise .zero))
  rw [← liftStart]
  exact .logical (.premise (.succ .zero))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
