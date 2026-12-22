import TimeTravelZF.CertificateSessionSeedTrial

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




open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)


open Session.Final (lateIdle)

def seedIdleAtLast (room : Return.Room D.k slot) (re : Session.ReentryRoom D.k slot)
    (A : Formula m) (x y : Term m) :
    let B := seedGuard D A x y
    let a := rise (rise x)
    let tab := rise (rise y)
    Procedure slot (seedLast D B x y)
      (.imp (lateIdle D a tab (.var 0)).neg (D.contract (m+2)).neg) := by
  let B := seedGuard D A x y
  let Γ := seedLast D B x y
  have body : Procedure slot Γ B.weaken.weaken := .logical (.premise (.succ .zero))
  have none : Procedure slot Γ (Session.Final.none D x y).weaken.weaken := body.conjLeft.conjRight
  rw [Session.Final.noneUp,Session.Final.noneUp] at none
  have miss : Procedure slot Γ (D.missed (rise (rise x)) (.var 1)) := by
    rw [← weakenMiss]
    exact .logical (.premise (.succ (.succ .zero)))
  have step := ((Session.Final.lateIdleLaw (D := D) room re (rise (rise x)) (rise (rise y))
    (.var 0) (.var 1)).impElim (slot.readFinal D room.wide (rise x) (rise y)
      (.logical (.premise .zero)))).impElim miss
  refine .impElim (.impElim (.impIntro (.impIntro (.impIntro (.impIntro ?_)))) step) none
  exact .impElim (.logical (.premise (.succ .zero)))
    (.impElim (.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise .zero))) (.logical (.premise (.succ (.succ .zero)))))

def seedConsequence (room : Return.Room D.k slot) (re : Session.ReentryRoom D.k slot)
    (compat : slot.Compatible (Inaccessible.Induction.language D.k))
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (A : Formula m) (x y : Term m)
    (step :
      let H := slot.seedScope D ok v G (seedGuard D A x y) x
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ w)
        (H.tail 0) (slot.form (extend σ) (D.contract (m+1))))
    (start :
      let H := slot.seedScope D ok v G (seedGuard D A x y) x
      HistoryRow (Inaccessible.Induction.language D.k) Δ (.unary .succ (.unary .succ w))
        (cons (slot.form (extend (extend σ)) (Register.last (occurrences D (rise x) (rise y))))
          (H.up.tail 0))
        (slot.form (extend (extend σ)) (lateIdle D (rise (rise x)) (rise (rise y)) (.var 0)).neg)) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0)
      (slot.form σ (seedGuard D A x y).neg) := by
  let B := seedGuard D A x y
  let H := slot.seedScope D ok v G B x
  have pop := slot.seedPopulated D ok v G B x
  have above : Procedure slot (seedTrial D B x)
      (Register.above (occurrences D (rise x) (rise y)) .zero) := by
    have body : Procedure slot (seedTrial D B x) B.weaken := .logical (.premise .zero)
    have entry : Procedure slot (seedTrial D B x)
        (Register.above (occurrences D x y) .zero).weaken := body.conjRight
    rw [Register.upAbove,liftOccurrences] at entry
    simpa only [rise,Term.rename_zero] using entry
  have reached := slot.underSeed D ok v G B x above
  have maximal := HistoryRow.apply (slot.sessionMaximum D ok v.up pop room.toRoom compat
    (rise x) (D.occurrence (rise x) (rise y))) reached
  have body := HistoryRow.apply (slot.underSeedLast D ok v G B x y
    (slot.seedIdleAtLast D room re A x y)) start
  have e : (D.contract (m+1)).neg.weaken = (D.contract (m+2)).neg := by
    rw [← Session.contractUp D (m+1)]
    rfl
  have done := slot.fromWitness ok room.wide v.up pop (D.contract (m+1)).neg maximal
    (by rw [e]; exact body)
  exact slot.seedEnd D ok v u room.toRoom compat B x (HistoryRow.apply done step)
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
