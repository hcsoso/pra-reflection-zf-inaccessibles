import TimeTravelZF.CertificateSessionReturnDistance

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

open Inaccessible.Induction.Provenance
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {G : Ambient Δ w}


open Restart.Cutoff.Guarded


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → prefixTest
open Inaccessible.Induction.Transfer.Funded (Model Packed.input Packed.fuel)
open Inaccessible.Induction.Countdown renaming lifted → upR
open TreeScan.Travel
set_option maxHeartbeats 4000000

open Dynamic
variable (D : Session)


open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
variable {slot : Slot 2}


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)

def returnDistance (gt : 3 < slot.arity)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (k : Nat) (cfg : History.Header m) (src : History.Row m) (c prev i : Term m)
    (base : HistoryRow L Δ w (G.tail 0) (slot.form σ (History.extendsBy prev src.tape i))) :
    HistoryRow L Δ w (G.tail 0)
      (slot.form σ (.eq (.binary Inaccessible.proper prev (nextRow k cfg src c).tape) .one)) := by
  have rule := Distance.afterReturn (slot := slot) (Δ := []) gt k cfg src c prev i
  exact HistoryRow.apply ((rule.run ok v G).history L) base

def departureProperRow (room : LoadRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels extra table t j : Term m) (src : History.Row m) (cfg : History.Header m)
    (dst : History.Row m) (c : Term m)
    (tape : dst.tape = D.destination (Restart.payload p src labels extra)
      (D.loop (Restart.payload p src labels extra) t j))
    (ready : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (Restart.available D.k (History.header (startInput D.fuel D.k p)) src labels)))
    (num : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (D.numerical (Restart.payload p src labels extra) table t j))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (.eq (.binary Inaccessible.proper src.tape (nextRow D.k cfg dst c).tape) .one)) := by
  let x := Restart.payload p src labels extra
  have h := departureDistanceRow D room ok v G p labels extra table t j src ready num
  refine returnDistance room.wide ok v G D.k cfg dst c src.tape
    (clock (D.loop x t j)) ?_
  rw [tape]
  exact h

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot