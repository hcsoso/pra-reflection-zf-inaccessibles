import TimeTravelZF.CertificateSessionPresent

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
open History.Generate


def presentFrom (room : Session.ReentryRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (x y z j : Term m)
    (h : HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.returning x y z j))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (D.present x y z j)) := by
  have rule : Procedure slot [] (.imp (D.returning x y z j) (D.present x y z j)) := by
    refine (.impIntro ?_)
    exact Session.presentAt (D := D) (a := x) (table := y) (t := z) (j := j) room
      (.logical (.premise .zero))
  have r := Template.Row.history (rule.run ok v G) (Inaccessible.Induction.language D.k)
  exact (HistoryRow.apply r h)

def presentTrial (room : Session.ReentryRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.returning (rise x) (rise y) (rise z) (.var 0))) (H.tail 0))
      (slot.form (extend σ) (D.present (rise x) (rise y) (rise z) (.var 0))) := by
  let H := slot.trialScope D ok v G B x y z
  have r : Procedure slot [D.returning (rise x) (rise y) (rise z) (.var 0)]
      (D.present (rise x) (rise y) (rise z) (.var 0)) :=
    Session.presentAt (D := D) (a := rise x) (table := rise y) (t := rise z) (j := .var 0)
      room (.logical (.premise .zero))
  exact Row.history (r.run ok v.up H) _

def reentryProof (room : Session.ReentryRoom D.k slot)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (B : Formula m) (x y z : Term m) :
    let H := slot.trialScope D ok v G B x y z
    HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
      (cons (slot.form (extend σ) (D.returning (rise x) (rise y) (rise z) (.var 0))) (H.tail 0))
      (slot.form (extend σ) (Register.above (registered D (rise x)
        (D.occurrence (rise x) (rise y))) .zero)) :=
  slot.reenterAt D room.toTripRoom ok v G B x y z
    (D.resumedData (rise x) (D.loop (rise x) (rise z) (.var 0))) (D.occurrence (rise x) (rise y))
    (slot.presentTrial D room ok v G B x y z)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
