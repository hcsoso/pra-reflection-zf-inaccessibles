import TimeTravelZF.CertificateSessionOfferStep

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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)



def minimumSend (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (P : Program 3) (i v x g q : Term n)
    (hit : Procedure slot Δ (.eq (.ternary P i (Travel.pair v x) g) q)) :
    Procedure slot Δ (.eq (.ternary (emitSelected k P) i (Travel.pair v x) g)
      (.ternary (Redirect.tickets k) i (Travel.pair v q) g)) := by
  let σ := triple i (Travel.pair v x) g
  have left : Procedure slot Δ (.eq (.app (Program.leftCode.apply₁ (.proj 1)) σ) v) :=
    .chainEq gt (.small gt (.unaryApp .leftCode (.project σ 1)))
      (.first lt (.small gt (.refl (Travel.pair v x))))
  exact .applyThree gt (Redirect.tickets k) (.small gt (.project σ 0))
    (.applyTwo gt .pairCode left hit) (.small gt (.project σ 2))

def minimumReply (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (k : Nat) (P : Program 3) (i v u x g q : Term n)
    (hit : Procedure slot Δ (.eq (.ternary P i (Travel.pair v x) g) q)) :
    Procedure slot Δ (.eq (.ternary (updateSelected k P) (Travel.pair i v) (Travel.pair u x) g)
      (.ternary (Redirect.updates k) (Travel.pair i v) (Travel.pair u q) g)) := by
  let σ := triple (Travel.pair i v) (Travel.pair u x) g
  have left (d : Fin 3) (y z : Term n) (e : σ d = Travel.pair y z) :
      Procedure slot Δ (.eq (.app (Program.leftCode.apply₁ (.proj d)) σ) y) := by
    have h := ArithmeticRow.unaryApp (Δ := Δ) .leftCode (.project σ d)
    rw [e] at h
    exact .chainEq gt (.small gt h) (.first lt (.small gt (.refl _)))
  have right (d : Fin 3) (y z : Term n) (e : σ d = Travel.pair y z) :
      Procedure slot Δ (.eq (.app (Program.rightCode.apply₁ (.proj d)) σ) z) := by
    have h := ArithmeticRow.unaryApp (Δ := Δ) .rightCode (.project σ d)
    rw [e] at h
    exact .chainEq gt (.small gt h) (.second lt (.small gt (.refl _)))
  have sub := Procedure.applyThree gt P (left 0 i v rfl)
    (.applyTwo gt .pairCode (right 0 i v rfl) (right 1 u x rfl)) (.small gt (.project σ 2))
  exact .applyThree gt (Redirect.updates k) (.small gt (.project σ 0))
    (.applyTwo gt .pairCode (left 1 u x rfl) (.chainEq gt sub hit)) (.small gt (.project σ 2))

def minimumObserved (D : Session) (a i q : Term n) :=
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g
  Formula.conj (.eq (instruction D.k D.policy g i) (.ternary (Redirect.tickets D.k) i (Travel.pair (v i) q) g))
    (.eq (D.qAt a (.unary .succ i))
      (.ternary (Redirect.updates D.k) (Travel.pair i (v i)) (Travel.pair (v (.unary .succ i)) q) g))

def minimumWord (D : Session) (P : Program 3) (a t : Term n) :=
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let v := reg D.k D.policy g j
  Term.ternary P j (Travel.pair v (offer v t)) g

def minimumOutputs (room : LoadRoom D.k slot) (P : Program 3) {q : Term n}
    (out : Procedure slot Δ (D.offerOutputs (emitSelected D.k P) (updateSelected D.k P) a t))
    (hit : Procedure slot Δ (.eq (D.minimumWord P a t) q)) :
    Procedure slot Δ (D.minimumObserved a (.unary .succ (clock t)) q) := by
  let g := packed D.fuel D.k a
  let j := Term.unary .succ (clock t)
  let v := reg D.k D.policy g
  let x := offer (v j) t
  exact join room.wide
    (.chainEq room.wide out.conjLeft (minimumSend room.wide room.fields D.k P j (v j) x g q hit))
    (.chainEq room.wide out.conjRight
      (minimumReply room.wide room.fields D.k P j (v j) (v (.unary .succ j)) x g q hit))

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
