import TimeTravelZF.CertificateSessionRebuild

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


def retag (gt : 3 < slot.arity) {k : Nat} {x y : Term n}
    (eq : Procedure slot Δ (.eq x y))
    (h : Procedure slot Δ (History.ready k (Generate.config x) src)) :
    Procedure slot Δ (History.ready k (Generate.config y) src) := by
  let P := History.ready k (Generate.config (.var 0)) (liftRow src)
  have inst (v : Term n) : P.instantiate v = History.ready k (Generate.config v) src := by
    simp only [P,Formula.instantiate,Provenance.subReady,subHeader,subRow,liftRow,dropRise,Generate.config]
    (subst_formulas Inaccessible.Deduction.Permanent.chargedBody fst snd)
    rfl
  rw [← inst]
  exact Procedure.changeAt gt P eq (by rw [inst]; exact h)

def checkedRow (room : Room D.k slot)
    (h : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (History.ready D.k (History.header (packed D.fuel D.k a)) (D.row a t)) := by
  have inv := inductionSafe (Δ := Δ) room D.policy (.unary (packedCost D.fuel) a) a (clock t)
  exact (inv.impElim h.conjLeft.conjLeft.conjLeft.conjLeft.conjLeft).conjLeft

def visible (D : Session) (p base a table t : Term n) :=
  let cfg := History.header (startInput D.fuel D.k p)
  Formula.conj (History.ready D.k cfg (D.row a t))
    (.conj (Internal.lower (D.row a t).grade .one)
      (.conj (D.restored p base t) (D.snapshot cfg.budget p a table t)))

def showRow (room : LoadRoom D.k slot)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (h : Procedure slot Δ (D.active (Restart.payload p src labels (Travel.pair base aux)) table t)) :
    Procedure slot Δ (D.visible p base (Restart.payload p src labels (Travel.pair base aux)) table t) := by
  let a := Restart.payload p src labels (Travel.pair base aux)
  have gt := room.wide
  have keep := restoreLog (D := D) (p := p) (src := src) (labels := labels) (base := base)
    (aux := aux) (table := table) (t := t) room.toSeedRoom h
  have snap := rebuild (D := D) (p := p) (a := a) (table := table) (t := t) gt h keep.conjLeft
  have same := (recover room D.fuel D.policy (Travel.pair base aux) ready).conjRight
  have budget := Procedure.unary gt .leftCode (.unary gt .leftCode same)
  refine join gt (retag (src := D.row a t) gt same
    (checkedRow (D := D) (a := a) (table := table) (t := t) room.toRoom h))
    (join gt h.conjRight.conjRight.conjLeft (join gt keep ?_))
  exact relocate gt (.symm gt budget) (.small gt (.refl _)) (.small gt (.refl _))
    snap.conjLeft snap.conjRight

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
