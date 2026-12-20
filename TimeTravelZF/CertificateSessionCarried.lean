import TimeTravelZF.CertificateArchiveReports

import TimeTravelZF.CertificateSessionRetention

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)

def carried (D : Session) (p a table t : Term n) :=
  let dst := D.row a t
  let cfg := History.header (startInput D.fuel D.k p)
  Formula.conj (physical D.k dst.log dst.board (snd (papers t)))
    (cargoAt D.fuel D.scanner p D.k cfg.budget table dst.log dst.board
      (snd (papers t)) (fst (localData t)) (fst (papers t)) (snd (snd (localData t))))

def transportTags (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (h : Procedure slot Δ (D.active (Restart.payload p src labels extra) table t)) :
    let dst := D.row (Restart.payload p src labels extra) t
    Procedure slot Δ (physical D.k dst.log dst.board (snd (papers t))) := by
  let x := Restart.payload p src labels extra
  have initial := (recover room D.fuel D.policy extra ready).conjLeft
  have records := h.conjLeft.conjLeft.conjLeft.conjLeft
  exact TagRun.retain (init := D.init) (emit := tickets D.k (runAt D.k D.send))
    (decide := updatesAt (replyAt D.k D.reply)) (idx := clock t) (a := x)
    (c := .unary (packedCost D.fuel) x) cap initial ready records.conjLeft records.conjRight.conjLeft

def recoverCargo (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (h : Procedure slot Δ (D.active (Restart.payload p src labels (Travel.pair base aux)) table t))
    (v : Procedure slot Δ (D.visible p base (Restart.payload p src labels (Travel.pair base aux)) table t)) :
    Procedure slot Δ (D.carried p (Restart.payload p src labels (Travel.pair base aux)) table t) :=
  join room.wide
    (transportTags (D := D) (table := table) (t := t) (extra := Travel.pair base aux) room cap ready h)
    v.conjRight.conjRight.conjRight.conjLeft

def certified (D : Session) (p base a table t prev : Term n) :=
  Formula.conj (D.identified p base a table t prev) (D.carried p a table t)

def certify (room : LoadRoom D.k slot) (cap : TagRun.Fits D.k slot)
    (bound : Slot.formulaPeak (pairLaw D.k Term.var) < slot.arity)
    (ready : Procedure slot Δ (available D.k (History.header (startInput D.fuel D.k p)) src labels))
    (num : Procedure slot Δ (D.numerical (Restart.payload p src labels (Travel.pair base aux)) table t j)) :
    let x := Restart.payload p src labels (Travel.pair base aux)
    Procedure slot Δ (D.certified p base x table (D.loop x t j) src.tape) := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  have r := identify (D := D) (base := base) (aux := aux) (table := table) (t := t)
    (j := j) room bound ready num
  exact join room.wide r (recoverCargo (D := D) (table := table) (base := base)
    (aux := aux) (t := D.loop x t j) room cap ready num.conjLeft r.conjLeft.conjLeft)

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
